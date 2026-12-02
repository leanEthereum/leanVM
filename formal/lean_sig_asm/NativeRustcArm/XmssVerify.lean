module

public import NativeRustcArm.Code.Common.Finalize.Names
public import NativeRustcArm.Code.Common.Memcpy.Names
public import NativeRustcArm.Code.Common.Memset.Names
public import NativeRustcArm.Code.Common.Update.Names
public import NativeRustcArm.Code.Xmss.LayerRead.Names
public import NativeRustcArm.Code.Xmss.WotsLeaf.Names
public import NativeRustcArm.Code.Xmss.XmssVerify.Names

public import NativeRustcArm.XmssVerify.ParseRun
public import NativeRustcArm.XmssVerify.Final

/-!
# `xmss_verify` meets its contract

`xmssVerify_spec`: `xmss_verify`, placed anywhere in a program whose callees meet their contracts,
meets `XmssVerifyPre`/`XmssVerifyPost` (`NativeRustcArm.Spec.XmssVerify`): the prologue, the key
copied to the frame and the layers parsed from the caller's signature (`parse`), the bottom and
top layers and the comparison with the key's root (`layers`).
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustcArm

/-- **`xmss_verify` meets its contract.** -/
public theorem xmssVerify_spec [ElfHost] {sec k : Nat} (hp : PlacedIn code sec k) {w : XmssInput}
    (hmemset : ElfSpec (label NativeRustcArm.Common.Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : ElfSpec (label NativeRustcArm.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hupdate : ElfSpec (label NativeRustcArm.Common.Update.entryLabel) UpdatePre UpdatePost)
    (hfinalize : ElfSpec (label NativeRustcArm.Common.Finalize.entryLabel) FinalizePre
      FinalizePost)
    (hwots : ElfSpec (label NativeRustcArm.Xmss.WotsLeaf.entryLabel) WotsLeafPre WotsLeafPost)
    (hfb : ElfSpec (label NativeRustcArm.Xmss.LayerRead.entryLabel) LayerReadPre LayerReadPost) :
    ElfSpec (label NativeRustcArm.Xmss.XmssVerify.entryLabel) (XmssVerifyPre w) (XmssVerifyPost w) := by
  intro m₀ hpre
  have P := pre_of hpre
  have Cs : Callees := ⟨hmemset, hmemcpy, hupdate, hfinalize, hwots, hfb⟩
  rw [hp.label NativeRustcArm.Xmss.XmssVerify.entry_at, NativeRustcArm.Xmss.XmssVerify.entryOffset, Nat.add_zero]
  exact parse hp hfb P fun st hpc h =>
    Eventually.mono_elf (layers hp Cs P hpc h) fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩

end NativeRustcArm.Xmss.XmssVerify
