module

public import SphincsAsm.Witness.EncArmWords.Basic
public import SphincsAsm.Witness.BytesArm.F0Bytes

/-!
# Words 960 to 1023 of `Sphincs.SphincsVerify.code` against the constructors of `Encodes`

Written by `run/enc_objdump_arm.py`. No proof here uses the decoder `decodeArmWord`.
-/

public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc NativeRustcArm NativeRustcArm.Encoding SphincsAsm.Witness.BytesArm

set_option maxRecDepth 100000 in
theorem verify_w960 : WordOk verifyBytes Sphincs.SphincsVerify.code 960 0x211644 0xf95527ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w961 : WordOk verifyBytes Sphincs.SphincsVerify.code 961 0x211648 0xf914b3eb := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w962 : WordOk verifyBytes Sphincs.SphincsVerify.code 962 0x21164c 0xca0e0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w963 : WordOk verifyBytes Sphincs.SphincsVerify.code 963 0x211650 0xf954c3eb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w964 : WordOk verifyBytes Sphincs.SphincsVerify.code 964 0x211654 0xf9552bed := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w965 : WordOk verifyBytes Sphincs.SphincsVerify.code 965 0x211658 0xf914bbe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w966 : WordOk verifyBytes Sphincs.SphincsVerify.code 966 0x21165c 0xf954c7e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w967 : WordOk verifyBytes Sphincs.SphincsVerify.code 967 0x211660 0xf954cff1 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w968 : WordOk verifyBytes Sphincs.SphincsVerify.code 968 0x211664 0xca0a016a := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w969 : WordOk verifyBytes Sphincs.SphincsVerify.code 969 0x211668 0xf914b7ec := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w970 : WordOk verifyBytes Sphincs.SphincsVerify.code 970 0x21166c 0xf9552feb := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w971 : WordOk verifyBytes Sphincs.SphincsVerify.code 971 0x211670 0xca0d0108 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w972 : WordOk verifyBytes Sphincs.SphincsVerify.code 972 0x211674 0xf914bfe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w973 : WordOk verifyBytes Sphincs.SphincsVerify.code 973 0x211678 0xf954cbe9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w974 : WordOk verifyBytes Sphincs.SphincsVerify.code 974 0x21167c 0xf95533ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w975 : WordOk verifyBytes Sphincs.SphincsVerify.code 975 0x211680 0xf914c7e8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w976 : WordOk verifyBytes Sphincs.SphincsVerify.code 976 0x211684 0xca0b0129 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w977 : WordOk verifyBytes Sphincs.SphincsVerify.code 977 0x211688 0xf914c3ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w978 : WordOk verifyBytes Sphincs.SphincsVerify.code 978 0x21168c 0xca0c0228 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w979 : WordOk verifyBytes Sphincs.SphincsVerify.code 979 0x211690 0xf914cbe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w980 : WordOk verifyBytes Sphincs.SphincsVerify.code 980 0x211694 0xf914cfe8 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w981 : WordOk verifyBytes Sphincs.SphincsVerify.code 981 0x211698 0x94000632 := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w982 : WordOk verifyBytes Sphincs.SphincsVerify.code 982 0x21169c 0xaa1f03f7 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w983 : WordOk verifyBytes Sphincs.SphincsVerify.code 983 0x2116a0 0xf91537ff := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w984 : WordOk verifyBytes Sphincs.SphincsVerify.code 984 0x2116a4 0x17ffffa3 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem verify_w985 : WordOk verifyBytes Sphincs.SphincsVerify.code 985 0x2116a8 0x914013f5 := by
  word_ok (apply Encodes.add_imm .S12)

set_option maxRecDepth 100000 in
theorem verify_w986 : WordOk verifyBytes Sphincs.SphincsVerify.code 986 0x2116ac 0x5280049a := by
  word_ok (apply Encodes.movz .LSL0)

set_option maxRecDepth 100000 in
theorem verify_w987 : WordOk verifyBytes Sphincs.SphincsVerify.code 987 0x2116b0 0x912382b5 := by
  word_ok (apply Encodes.add_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w988 : WordOk verifyBytes Sphincs.SphincsVerify.code 988 0x2116b4 0x14000004 := by
  word_ok (apply Encodes.b)

set_option maxRecDepth 100000 in
theorem verify_w989 : WordOk verifyBytes Sphincs.SphincsVerify.code 989 0x2116b8 0xcb16035a := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w990 : WordOk verifyBytes Sphincs.SphincsVerify.code 990 0x2116bc 0x8b1602b5 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w991 : WordOk verifyBytes Sphincs.SphincsVerify.code 991 0x2116c0 0xb4000b9a := by
  word_ok (apply Encodes.cbz)

set_option maxRecDepth 100000 in
theorem verify_w992 : WordOk verifyBytes Sphincs.SphincsVerify.code 992 0x2116c4 0xcb170328 := by
  word_ok (apply Encodes.sub_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w993 : WordOk verifyBytes Sphincs.SphincsVerify.code 993 0x2116c8 0xeb08035f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w994 : WordOk verifyBytes Sphincs.SphincsVerify.code 994 0x2116cc 0x9a883356 := by
  word_ok (apply Encodes.csel .CC)

set_option maxRecDepth 100000 in
theorem verify_w995 : WordOk verifyBytes Sphincs.SphincsVerify.code 995 0x2116d0 0x8b1702c1 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w996 : WordOk verifyBytes Sphincs.SphincsVerify.code 996 0x2116d4 0xeb17003f := by
  word_ok (apply Encodes.subs_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w997 : WordOk verifyBytes Sphincs.SphincsVerify.code 997 0x2116d8 0x54003ac3 := by
  word_ok (apply Encodes.b_cond .CC)

set_option maxRecDepth 100000 in
theorem verify_w998 : WordOk verifyBytes Sphincs.SphincsVerify.code 998 0x2116dc 0xf102243f := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w999 : WordOk verifyBytes Sphincs.SphincsVerify.code 999 0x2116e0 0x54003a82 := by
  word_ok (apply Encodes.b_cond .CS)

set_option maxRecDepth 100000 in
theorem verify_w1000 : WordOk verifyBytes Sphincs.SphincsVerify.code 1000 0x2116e4 0x8b170280 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1001 : WordOk verifyBytes Sphincs.SphincsVerify.code 1001 0x2116e8 0xaa1503e1 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1002 : WordOk verifyBytes Sphincs.SphincsVerify.code 1002 0x2116ec 0xaa1603e2 := by
  word_ok (apply Encodes.orr_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1003 : WordOk verifyBytes Sphincs.SphincsVerify.code 1003 0x2116f0 0x97fffbef := by
  word_ok (apply Encodes.bl)

set_option maxRecDepth 100000 in
theorem verify_w1004 : WordOk verifyBytes Sphincs.SphincsVerify.code 1004 0x2116f4 0xf95537e8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1005 : WordOk verifyBytes Sphincs.SphincsVerify.code 1005 0x2116f8 0x8b160117 := by
  word_ok (apply Encodes.add_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1006 : WordOk verifyBytes Sphincs.SphincsVerify.code 1006 0x2116fc 0xf10222ff := by
  word_ok (apply Encodes.subs_imm .S0)

set_option maxRecDepth 100000 in
theorem verify_w1007 : WordOk verifyBytes Sphincs.SphincsVerify.code 1007 0x211700 0xf91537f7 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1008 : WordOk verifyBytes Sphincs.SphincsVerify.code 1008 0x211704 0x54fffda1 := by
  word_ok (apply Encodes.b_cond .NE)

set_option maxRecDepth 100000 in
theorem verify_w1009 : WordOk verifyBytes Sphincs.SphincsVerify.code 1009 0x211708 0xf954f3e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1010 : WordOk verifyBytes Sphincs.SphincsVerify.code 1010 0x21170c 0xf9548fee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1011 : WordOk verifyBytes Sphincs.SphincsVerify.code 1011 0x211710 0xf954f7ea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1012 : WordOk verifyBytes Sphincs.SphincsVerify.code 1012 0x211714 0xf95493ef := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1013 : WordOk verifyBytes Sphincs.SphincsVerify.code 1013 0x211718 0xf954fbe8 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1014 : WordOk verifyBytes Sphincs.SphincsVerify.code 1014 0x21171c 0xf954fff0 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1015 : WordOk verifyBytes Sphincs.SphincsVerify.code 1015 0x211720 0xca0901c9 := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1016 : WordOk verifyBytes Sphincs.SphincsVerify.code 1016 0x211724 0xf9549bee := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1017 : WordOk verifyBytes Sphincs.SphincsVerify.code 1017 0x211728 0xf95503ec := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1018 : WordOk verifyBytes Sphincs.SphincsVerify.code 1018 0x21172c 0xca0a01ea := by
  word_ok (apply Encodes.eor_s .LSL)

set_option maxRecDepth 100000 in
theorem verify_w1019 : WordOk verifyBytes Sphincs.SphincsVerify.code 1019 0x211730 0xf9148fe9 := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1020 : WordOk verifyBytes Sphincs.SphincsVerify.code 1020 0x211734 0xf95497e9 := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1021 : WordOk verifyBytes Sphincs.SphincsVerify.code 1021 0x211738 0xf91493ea := by
  word_ok (apply Encodes.str64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1022 : WordOk verifyBytes Sphincs.SphincsVerify.code 1022 0x21173c 0xf9549fea := by
  word_ok (apply Encodes.ldr64_uimm)

set_option maxRecDepth 100000 in
theorem verify_w1023 : WordOk verifyBytes Sphincs.SphincsVerify.code 1023 0x211740 0xf95507ed := by
  word_ok (apply Encodes.ldr64_uimm)

/-- Words 960 to 1023. -/
theorem verify_words15 :
    WordOk verifyBytes Sphincs.SphincsVerify.code 960 0x211644 0xf95527ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 961 0x211648 0xf914b3eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 962 0x21164c 0xca0e0129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 963 0x211650 0xf954c3eb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 964 0x211654 0xf9552bed ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 965 0x211658 0xf914bbe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 966 0x21165c 0xf954c7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 967 0x211660 0xf954cff1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 968 0x211664 0xca0a016a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 969 0x211668 0xf914b7ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 970 0x21166c 0xf9552feb ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 971 0x211670 0xca0d0108 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 972 0x211674 0xf914bfe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 973 0x211678 0xf954cbe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 974 0x21167c 0xf95533ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 975 0x211680 0xf914c7e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 976 0x211684 0xca0b0129 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 977 0x211688 0xf914c3ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 978 0x21168c 0xca0c0228 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 979 0x211690 0xf914cbe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 980 0x211694 0xf914cfe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 981 0x211698 0x94000632 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 982 0x21169c 0xaa1f03f7 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 983 0x2116a0 0xf91537ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 984 0x2116a4 0x17ffffa3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 985 0x2116a8 0x914013f5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 986 0x2116ac 0x5280049a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 987 0x2116b0 0x912382b5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 988 0x2116b4 0x14000004 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 989 0x2116b8 0xcb16035a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 990 0x2116bc 0x8b1602b5 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 991 0x2116c0 0xb4000b9a ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 992 0x2116c4 0xcb170328 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 993 0x2116c8 0xeb08035f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 994 0x2116cc 0x9a883356 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 995 0x2116d0 0x8b1702c1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 996 0x2116d4 0xeb17003f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 997 0x2116d8 0x54003ac3 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 998 0x2116dc 0xf102243f ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 999 0x2116e0 0x54003a82 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1000 0x2116e4 0x8b170280 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1001 0x2116e8 0xaa1503e1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1002 0x2116ec 0xaa1603e2 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1003 0x2116f0 0x97fffbef ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1004 0x2116f4 0xf95537e8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1005 0x2116f8 0x8b160117 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1006 0x2116fc 0xf10222ff ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1007 0x211700 0xf91537f7 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1008 0x211704 0x54fffda1 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1009 0x211708 0xf954f3e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1010 0x21170c 0xf9548fee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1011 0x211710 0xf954f7ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1012 0x211714 0xf95493ef ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1013 0x211718 0xf954fbe8 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1014 0x21171c 0xf954fff0 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1015 0x211720 0xca0901c9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1016 0x211724 0xf9549bee ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1017 0x211728 0xf95503ec ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1018 0x21172c 0xca0a01ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1019 0x211730 0xf9148fe9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1020 0x211734 0xf95497e9 ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1021 0x211738 0xf91493ea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1022 0x21173c 0xf9549fea ∧
    WordOk verifyBytes Sphincs.SphincsVerify.code 1023 0x211740 0xf95507ed :=
  ⟨verify_w960, verify_w961, verify_w962, verify_w963, verify_w964, verify_w965, verify_w966,
    verify_w967, verify_w968, verify_w969, verify_w970, verify_w971, verify_w972, verify_w973,
    verify_w974, verify_w975, verify_w976, verify_w977, verify_w978, verify_w979, verify_w980,
    verify_w981, verify_w982, verify_w983, verify_w984, verify_w985, verify_w986, verify_w987,
    verify_w988, verify_w989, verify_w990, verify_w991, verify_w992, verify_w993, verify_w994,
    verify_w995, verify_w996, verify_w997, verify_w998, verify_w999, verify_w1000, verify_w1001,
    verify_w1002, verify_w1003, verify_w1004, verify_w1005, verify_w1006, verify_w1007,
    verify_w1008, verify_w1009, verify_w1010, verify_w1011, verify_w1012, verify_w1013,
    verify_w1014, verify_w1015, verify_w1016, verify_w1017, verify_w1018, verify_w1019,
    verify_w1020, verify_w1021, verify_w1022, verify_w1023⟩

end SphincsAsm.Witness.EncArmWords

end

/-- info: 'SphincsAsm.Witness.EncArmWords.verify_words15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.Witness.EncArmWords.verify_words15
