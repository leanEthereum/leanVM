module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F7Bytes

/-!
# Words 832 to 875 of `Sphincs.WotsLeaf.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem wots_w832 : WordOk wotsBytes Sphincs.WotsLeaf.code 832 0x2143d8 0xf940c3ed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w833 : WordOk wotsBytes Sphincs.WotsLeaf.code 833 0x2143dc 0xf903a7ec := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w834 : WordOk wotsBytes Sphincs.WotsLeaf.code 834 0x2143e0 0x795853ec := by
  word_ok (apply Encodes.ldrh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w835 : WordOk wotsBytes Sphincs.WotsLeaf.code 835 0x2143e4 0xf9039be9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w836 : WordOk wotsBytes Sphincs.WotsLeaf.code 836 0x2143e8 0xf9039fea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w837 : WordOk wotsBytes Sphincs.WotsLeaf.code 837 0x2143ec 0xa95b2be9 := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w838 : WordOk wotsBytes Sphincs.WotsLeaf.code 838 0x2143f0 0xf90397e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w839 : WordOk wotsBytes Sphincs.WotsLeaf.code 839 0x2143f4 0xf80211a8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w840 : WordOk wotsBytes Sphincs.WotsLeaf.code 840 0x2143f8 0xf943a7e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w841 : WordOk wotsBytes Sphincs.WotsLeaf.code 841 0x2143fc 0xf903a3eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w842 : WordOk wotsBytes Sphincs.WotsLeaf.code 842 0x214400 0xf9038bea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w843 : WordOk wotsBytes Sphincs.WotsLeaf.code 843 0x214404 0xa95c2beb := by
  word_ok (apply Encodes.ldp64 none)

set_option maxRecDepth 100000 in
theorem wots_w844 : WordOk wotsBytes Sphincs.WotsLeaf.code 844 0x214408 0xf80411a8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w845 : WordOk wotsBytes Sphincs.WotsLeaf.code 845 0x21440c 0xf9439be8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w846 : WordOk wotsBytes Sphincs.WotsLeaf.code 846 0x214410 0xf90387e9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w847 : WordOk wotsBytes Sphincs.WotsLeaf.code 847 0x214414 0xf90393ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w848 : WordOk wotsBytes Sphincs.WotsLeaf.code 848 0x214418 0xf9460fea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w849 : WordOk wotsBytes Sphincs.WotsLeaf.code 849 0x21441c 0xf80011a9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w850 : WordOk wotsBytes Sphincs.WotsLeaf.code 850 0x214420 0xf9439fe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w851 : WordOk wotsBytes Sphincs.WotsLeaf.code 851 0x214424 0xf80291a8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w852 : WordOk wotsBytes Sphincs.WotsLeaf.code 852 0x214428 0xf943a3e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w853 : WordOk wotsBytes Sphincs.WotsLeaf.code 853 0x21442c 0xf9038feb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w854 : WordOk wotsBytes Sphincs.WotsLeaf.code 854 0x214430 0xf94613eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w855 : WordOk wotsBytes Sphincs.WotsLeaf.code 855 0x214434 0xf903abea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w856 : WordOk wotsBytes Sphincs.WotsLeaf.code 856 0x214438 0xf80491aa := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w857 : WordOk wotsBytes Sphincs.WotsLeaf.code 857 0x21443c 0xf94393ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w858 : WordOk wotsBytes Sphincs.WotsLeaf.code 858 0x214440 0xf80311a9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w859 : WordOk wotsBytes Sphincs.WotsLeaf.code 859 0x214444 0xf9438be9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w860 : WordOk wotsBytes Sphincs.WotsLeaf.code 860 0x214448 0xf80391a8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w861 : WordOk wotsBytes Sphincs.WotsLeaf.code 861 0x21444c 0xf9438fe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w862 : WordOk wotsBytes Sphincs.WotsLeaf.code 862 0x214450 0xf903afeb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem wots_w863 : WordOk wotsBytes Sphincs.WotsLeaf.code 863 0x214454 0x790ec3ec := by
  word_ok (apply Encodes.strh_uimm)

set_option maxRecDepth 100000 in
theorem wots_w864 : WordOk wotsBytes Sphincs.WotsLeaf.code 864 0x214458 0xf80511ab := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w865 : WordOk wotsBytes Sphincs.WotsLeaf.code 865 0x21445c 0x780591ac := by
  word_ok (apply Encodes.sturh)

set_option maxRecDepth 100000 in
theorem wots_w866 : WordOk wotsBytes Sphincs.WotsLeaf.code 866 0x214460 0xf80091a9 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w867 : WordOk wotsBytes Sphincs.WotsLeaf.code 867 0x214464 0xf80111a8 := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w868 : WordOk wotsBytes Sphincs.WotsLeaf.code 868 0x214468 0xf80191aa := by
  word_ok (apply Encodes.stur64)

set_option maxRecDepth 100000 in
theorem wots_w869 : WordOk wotsBytes Sphincs.WotsLeaf.code 869 0x21446c 0x390001b5 := by
  word_ok (apply Encodes.strb_uimm)

set_option maxRecDepth 100000 in
theorem wots_w870 : WordOk wotsBytes Sphincs.WotsLeaf.code 870 0x214470 0x17ffffab := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem wots_w871 : WordOk wotsBytes Sphincs.WotsLeaf.code 871 0x214474 0x90000082 := by
  word_ok (apply Encodes.adrp)

set_option maxRecDepth 100000 in
theorem wots_w872 : WordOk wotsBytes Sphincs.WotsLeaf.code 872 0x214478 0x9118a042 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem wots_w873 : WordOk wotsBytes Sphincs.WotsLeaf.code 873 0x21447c 0xaa1f03e0 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w874 : WordOk wotsBytes Sphincs.WotsLeaf.code 874 0x214480 0xaa1903e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem wots_w875 : WordOk wotsBytes Sphincs.WotsLeaf.code 875 0x214484 0x97fffaa2 := by
  word_ok (apply Encodes.bl)

/-- Words 832 to 875. -/
theorem wots_words13 :
    WordOk wotsBytes Sphincs.WotsLeaf.code 832 0x2143d8 0xf940c3ed ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 833 0x2143dc 0xf903a7ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 834 0x2143e0 0x795853ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 835 0x2143e4 0xf9039be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 836 0x2143e8 0xf9039fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 837 0x2143ec 0xa95b2be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 838 0x2143f0 0xf90397e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 839 0x2143f4 0xf80211a8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 840 0x2143f8 0xf943a7e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 841 0x2143fc 0xf903a3eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 842 0x214400 0xf9038bea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 843 0x214404 0xa95c2beb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 844 0x214408 0xf80411a8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 845 0x21440c 0xf9439be8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 846 0x214410 0xf90387e9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 847 0x214414 0xf90393ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 848 0x214418 0xf9460fea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 849 0x21441c 0xf80011a9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 850 0x214420 0xf9439fe9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 851 0x214424 0xf80291a8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 852 0x214428 0xf943a3e8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 853 0x21442c 0xf9038feb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 854 0x214430 0xf94613eb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 855 0x214434 0xf903abea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 856 0x214438 0xf80491aa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 857 0x21443c 0xf94393ea ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 858 0x214440 0xf80311a9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 859 0x214444 0xf9438be9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 860 0x214448 0xf80391a8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 861 0x21444c 0xf9438fe8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 862 0x214450 0xf903afeb ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 863 0x214454 0x790ec3ec ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 864 0x214458 0xf80511ab ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 865 0x21445c 0x780591ac ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 866 0x214460 0xf80091a9 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 867 0x214464 0xf80111a8 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 868 0x214468 0xf80191aa ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 869 0x21446c 0x390001b5 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 870 0x214470 0x17ffffab ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 871 0x214474 0x90000082 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 872 0x214478 0x9118a042 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 873 0x21447c 0xaa1f03e0 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 874 0x214480 0xaa1903e1 ∧
    WordOk wotsBytes Sphincs.WotsLeaf.code 875 0x214484 0x97fffaa2 :=
  ⟨wots_w832, wots_w833, wots_w834, wots_w835, wots_w836, wots_w837, wots_w838, wots_w839,
    wots_w840, wots_w841, wots_w842, wots_w843, wots_w844, wots_w845, wots_w846, wots_w847,
    wots_w848, wots_w849, wots_w850, wots_w851, wots_w852, wots_w853, wots_w854, wots_w855,
    wots_w856, wots_w857, wots_w858, wots_w859, wots_w860, wots_w861, wots_w862, wots_w863,
    wots_w864, wots_w865, wots_w866, wots_w867, wots_w868, wots_w869, wots_w870, wots_w871,
    wots_w872, wots_w873, wots_w874, wots_w875⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.wots_words13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.wots_words13
