module

public import ProverAsm.Contract.Prove.LoadedImage

/-!
# The objects of the pinned assembly that no other list names

Written by `image-lean.py` from the pinned assembly. Do not edit. `runObjects`: the objects that both entries read:
52 constants, 9 jump tables, 34 vtable words. `proveObjects`: the objects that only
Prove reads: 139 constants, 9 jump tables, 48 vtable words. An entry reads an object
when a chain of names from the entry point leads to it, so the lists are an upper bound.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64

@[expose] public section

/-- The constants that both entries read, part 0. -/
def runTables0 : List (Label × List UInt8) := [
  (".LCPI66_0", [191, 191, 191, 191, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI66_1", [1, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI195_0", [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI195_1", [56, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI195_2", [32, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI195_3", [255, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI195_4", [16, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI195_5", [4, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI273_0", [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]),
  (".LCPI276_0", [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]),
  (".LCPI277_0", [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]),
  (".LCPI278_0", [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]),
  (".LCPI475_0", [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]),
  (".LCPI475_1", [18, 0, 0, 0, 12, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI475_2", [0, 4, 8, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI475_3", [255, 63, 63, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI475_4", [240, 128, 128, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI475_5", [0, 0, 48, 67, 0, 0, 48, 69, 0, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI475_6", [0, 0, 0, 0, 0, 0, 48, 67, 0, 0, 0, 0, 0, 0, 48, 69]),
  (".LCPI475_8", [255, 255, 255, 255, 255, 255, 255, 127, 255, 255, 255, 255, 255, 255, 255, 127]),
  (".LCPI475_10", [0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 128]),
  (".LCPI475_13", [209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209]),
  (".LCPI475_14", [0, 0, 0, 0, 0, 0, 0, 0, 46, 46, 46, 46, 46, 46, 46, 46]),
  (".LCPI475_15", [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (".LCPI475_7", [0, 0, 0, 0, 0, 0, 89, 64]),
  (".LCPI475_9", [0, 0, 0, 0, 0, 0, 240, 63]),
  (".LCPI475_11", [0, 0, 0, 0, 0, 0, 224, 67]),
  (".LCPI475_12", [255, 255, 255, 255, 255, 255, 239, 67]),
  (".LCPI480_0", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI484_0", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
  (".LCPI484_1", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI485_0", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195])]

/-- The constants that both entries read, part 1. -/
def runTables1 : List (Label × List UInt8) := [
  (".LCPI485_1", [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI485_2", [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]),
  (".LCPI487_0", [0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1]),
  (".LCPI496_0", [0, 0, 1, 0]),
  (".LCPI498_0", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI502_0", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI502_1", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
  (".LCPI502_2", [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]),
  (".LCPI505_0", [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]),
  (".LCPI520_0", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI520_1", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
  (".LCPI522_0", [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]),
  (".LCPI530_0", [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]),
  (".LCPI531_0", [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]),
  (".LCPI540_0", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI545_0", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI546_0", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI551_0", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI557_0", [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]),
  (".LCPI593_1", [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

/-- The constants that both entries read. -/
def runTables : List (Label × List UInt8) :=
  runTables0 ++ runTables1

/-- The alignments of the constants that both entries read, part 0. -/
def runAligns0 : List (Label × Nat) := [
  (".LCPI66_0", 16),
  (".LCPI195_0", 32),
  (".LCPI273_0", 16),
  (".LCPI276_0", 16),
  (".LCPI277_0", 16),
  (".LCPI278_0", 16),
  (".LCPI475_0", 16),
  (".LCPI475_6", 16),
  (".LCPI480_0", 16),
  (".LCPI484_0", 16),
  (".LCPI484_1", 16),
  (".LCPI485_0", 16),
  (".LCPI485_1", 16),
  (".LCPI485_2", 16),
  (".LCPI487_0", 16),
  (".LCPI498_0", 16),
  (".LCPI502_0", 16),
  (".LCPI502_1", 16),
  (".LCPI502_2", 16),
  (".LCPI505_0", 16),
  (".LCPI520_0", 16),
  (".LCPI520_1", 16),
  (".LCPI522_0", 16),
  (".LCPI530_0", 16),
  (".LCPI531_0", 16),
  (".LCPI540_0", 16),
  (".LCPI545_0", 16),
  (".LCPI546_0", 16),
  (".LCPI551_0", 16),
  (".LCPI557_0", 16),
  (".LCPI593_1", 32)]

/-- The alignments of the constants that both entries read. -/
def runAligns : List (Label × Nat) :=
  runAligns0

/-- The jump tables that both entries read, part 0. -/
def runJumps0 : List (Label × List Label) := [
  (".LJTI20_0", [".LLeanvmProverPinDecodeOp_8", ".LLeanvmProverPinDecodeOp_10", ".LLeanvmProverPinDecodeOp_18",
      ".LLeanvmProverPinDecodeOp_20", ".LLeanvmProverPinDecodeOp_15", ".LLeanvmProverPinDecodeOp_2"]),
  (".LJTI66_0", [".LFmtPad_30", ".LFmtPad_31", ".LFmtPad_32", ".LFmtPad_30"]),
  (".LJTI70_0", [".LFmtPadIntegral_20", ".LFmtPadIntegral_12", ".LFmtPadIntegral_21", ".LFmtPadIntegral_12"]),
  (".LJTI191_0", [".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
      ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
      ".LIsaCompiledProgramCompiledProgram_11", ".LIsaCompiledProgramCompiledProgram_13",
      ".LIsaCompiledProgramCompiledProgram_11", ".LIsaCompiledProgramCompiledProgram_11",
      ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
      ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
      ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_13",
      ".LIsaCompiledProgramCompiledProgram_13", ".LIsaCompiledProgramCompiledProgram_10"]),
  (".LJTI484_0", [".LExecuteMem_50", ".LExecuteMem_28", ".LExecuteMem_28", ".LExecuteMem_28", ".LExecuteMem_28",
      ".LExecuteMem_128", ".LExecuteMem_154", ".LExecuteMem_100", ".LExecuteMem_183", ".LExecuteMem_71",
      ".LExecuteMem_176", ".LExecuteMem_43", ".LExecuteMem_63", ".LExecuteMem_146", ".LExecuteMem_36",
      ".LExecuteMem_83"]),
  (".LJTI484_1", [".LExecuteMem_29", ".LExecuteMem_405", ".LExecuteMem_79", ".LExecuteMem_93"]),
  (".LJTI484_2", [".LExecuteMem_548", ".LExecuteMem_548", ".LExecuteMem_584", ".LExecuteMem_567",
      ".LExecuteMem_595", ".LExecuteMem_586"]),
  (".LJTI520_0", [".LSegmentsSegment_32", ".LSegmentsSegment_125", ".LSegmentsSegment_76", ".LSegmentsSegment_87",
      ".LSegmentsSegment_52", ".LSegmentsSegment_132", ".LSegmentsSegment_146", ".LSegmentsSegment_92",
      ".LSegmentsSegment_180", ".LSegmentsSegment_68", ".LSegmentsSegment_173", ".LSegmentsSegment_45",
      ".LSegmentsSegment_60", ".LSegmentsSegment_138", ".LSegmentsSegment_38", ".LSegmentsSegment_77"]),
  (".LJTI520_1", [".LSegmentsSegment_809", ".LSegmentsSegment_809", ".LSegmentsSegment_838",
      ".LSegmentsSegment_829", ".LSegmentsSegment_855", ".LSegmentsSegment_845"])]

/-- The jump tables that both entries read. -/
def runJumps : List (Label × List Label) :=
  runJumps0

/-- The vtables' words that both entries read, part 0. -/
def runSlots0 : List (Label × Nat × Label) := [
  (".Lanon.956c2138a7bb8df15f36d286a72196fe.39", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCsgFX3jaOk65H_5alloc6string6StringECsd8h9mZOP97a_3isa"),
  (".Lanon.956c2138a7bb8df15f36d286a72196fe.39", 24,
    "_RNvXsZ_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt5Write9write_str.277"),
  (".Lanon.956c2138a7bb8df15f36d286a72196fe.39", 32,
    "_RNvXsZ_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt5Write10write_char.278"),
  (".Lanon.956c2138a7bb8df15f36d286a72196fe.39", 40,
    "_RNvYNtNtCsgFX3jaOk65H_5alloc6string6StringNtNtCskADBYZwJmSU_4core3fmt5Write9write_fmtCsd8h9mZOP97a_3isa"),
  (".Lanon.956c2138a7bb8df15f36d286a72196fe.57", 24,
    "_RNvXsK_NtCskADBYZwJmSU_4core3fmtNtB5_5ErrorNtB5_5Debug3fmt.276"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.13", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_11map_collectINtNtCskADBYZwJmSU_4core6option6OptionTNtNtNt\
      CsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute3RunNtNtB1H_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3\
      VecAyj19_EEENCNCNvB2E_8dispatchs0_00E0E0INtNtNtB15_3ops8function6FnOnceTjjEE9call_once6vtableB1J_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.13", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectINtNtCskADBYZwJmSU_4core6option6OptionTNtNtNtCsfRV\
      UItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute3RunNtNtB1C_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3VecAy\
      j19_EEENCNCNvB2z_8dispatchs0_00E0E0B1E_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.13", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectINtNtCskADBYZwJmSU_4core6option6OptionTNtNtNtCsfRV\
      UItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute3RunNtNtB1C_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3VecAy\
      j19_EEENCNCNvB2z_8dispatchs0_00E0E0B1E_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.16", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_11map_collectTINtNtCsgFX3jaOk65H_5alloc3vec3VecTRejEEIB12_\
      mEbENCNvMs7_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB1V_4Plan3new0E0E0INtNtNtCskADBYZwJmSU_4c\
      ore3ops8function6FnOnceTjjEE9call_once6vtableB1Z_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.16", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectTINtNtCsgFX3jaOk65H_5alloc3vec3VecTRejEEIBX_mEbENC\
      NvMs7_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB1P_4Plan3new0E0E0B1T_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.16", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectTINtNtCsgFX3jaOk65H_5alloc3vec3VecTRejEEIBX_mEbENC\
      NvMs7_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB1P_4Plan3new0E0E0B1T_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.21", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x\
      86v3clmul3cpu7execute3RunNtNtB1d_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3VecAyj19_EEKj1_NCINvB9_10chunk\
      s_mutB18_NCINvB9_12for_each_mutB18_NCNvB2a_6finish0E0E0E0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE\
      9call_once6vtableB1f_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.21", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3c\
      lmul3cpu7execute3RunNtNtB18_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3VecAyj19_EEKj1_NCINvB4_10chunks_mut\
      B13_NCINvB4_12for_each_mutB13_NCNvB25_6finish0E0E0E0E0B1a_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.21", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3c\
      lmul3cpu7execute3RunNtNtB18_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3VecAyj19_EEKj1_NCINvB4_10chunks_mut\
      B13_NCINvB4_12for_each_mutB13_NCNvB25_6finish0E0E0E0E0B1a_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.22", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutmKj1_NCINvB9_10chunks_mutmNCNvNtNtCsf\
      RVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments6finishs0_0E0E0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOn\
      ceTjjEE9call_once6vtableB1G_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.22", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutmKj1_NCINvB4_10chunks_mutmNCNvNtNtCsfRVUIt\
      dVKpH_23lean_vm_core_x86v3clmul3cpu8segments6finishs0_0E0E0E0B1B_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.22", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutmKj1_NCINvB4_10chunks_mutmNCNvNtNtCsfRVUIt\
      dVKpH_23lean_vm_core_x86v3clmul3cpu8segments6finishs0_0E0E0E0B1B_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.49", 24,
    "_RNSNvYNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLo\
      ckTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints4GPowNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5fie\
      ld6gf2_643F64EE10initializeNCINvB1f_11get_or_initNCNvB1O_12bounded_dlog0E0zE0E0INtNtNtCskADBYZwJmSU_4core3ops8\
      function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableB1S_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.49", 32,
    "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockTNt\
      NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints4GPowNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf\
      2_643F64EE10initializeNCINvB1a_11get_or_initNCNvB1J_12bounded_dlog0E0zE0E0B1N_"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.302", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuardINtNtB4_6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB4_3any3AnyNtNtB4_6marker4SendEL_EEEEECs1Q\
      7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.302", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.303", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuarduEEECs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.303", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.304", 24,
    "_RNvXsK_NtCskADBYZwJmSU_4core3fmtNtB5_5ErrorNtB5_5Debug3fmt.293"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.305", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.305", 24,
    "_RNvXNtNtCskADBYZwJmSU_4core2io5errorNtB2_5ErrorNtNtB6_3fmt5Debug3fmt"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.564", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCsgFX3jaOk65H_5alloc6string6StringECsfRVUItdVKpH_23lean_vm_core_x8\
      6v3clmul"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.564", 24,
    "_RNvXsZ_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt5Write9write_str.295"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.564", 32,
    "_RNvXsZ_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt5Write10write_char.296"),
  (".Lanon.fa7bb112913a791c48da4d7d7df50f96.564", 40,
    "_RNvYNtNtCsgFX3jaOk65H_5alloc6string6StringNtNtCskADBYZwJmSU_4core3fmt5Write9write_fmtCsfRVUItdVKpH_23lean_vm_\
      core_x86v3clmul"),
  (".Lanon.607ba1a7bd7acfc380732952602b524f.39", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuardINtNtB4_6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB4_3any3AnyNtNtB4_6marker4SendEL_EEEEECsbE\
      INLP2WzYj_8parallel"),
  (".Lanon.607ba1a7bd7acfc380732952602b524f.39", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCsbEINLP2WzYj_8parallel")]

/-- The vtables' words that both entries read, part 1. -/
def runSlots1 : List (Label × Nat × Label) := [
  (".Lanon.d74135bdccc798679365a46b1d65ca28.156", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECs8ZKwes1zzDd_3std"),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.156", 24,
    "_RNvXNtNtCskADBYZwJmSU_4core2io5errorNtB2_5ErrorNtNtB6_3fmt5Debug3fmt")]

/-- The vtables' words that both entries read. -/
def runSlots : List (Label × Nat × Label) :=
  runSlots0 ++ runSlots1

/-- **The objects that both entries read** and no other list of the package names. -/
def runObjects : Image where
  tables := runTables
  aligns := runAligns
  slots := runSlots
  jumps := runJumps

/-- The constants that only Prove reads, part 0. -/
def proveTables0 : List (Label × List UInt8) := [
  (".LCPI205_0", [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI205_1", [0, 144, 1, 0, 0, 0, 0, 0]),
  (".LCPI205_2", [0, 64, 6, 0, 0, 0, 0, 0]),
  (".LCPI205_3", [0, 128, 12, 0, 0, 0, 0, 0]),
  (".LCPI205_4", [0, 192, 18, 0, 0, 0, 0, 0]),
  (".LCPI205_5", [16, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_0", [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_14", [0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0,
      255, 0]),
  (".LCPI228_15", [0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255,
      0, 0]),
  (".LCPI228_16", [0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0,
      0, 0]),
  (".LCPI228_17", [0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0,
      0, 0]),
  (".LCPI228_18", [0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0,
      0, 0]),
  (".LCPI228_19", [0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0,
      0, 0]),
  (".LCPI228_22", [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 16, 32, 48, 64, 80, 96, 112, 128, 144,
      160, 176, 192, 208, 224, 240]),
  (".LCPI228_23", [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4]),
  (".LCPI228_29", [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 16, 16, 16, 16]),
  (".LCPI228_30", [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32]),
  (".LCPI228_31", [64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
      64, 64, 64, 64, 64, 64, 64, 64]),
  (".LCPI228_32", [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128,
      128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]),
  (".LCPI228_1", [5, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_2", [8, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_5", [3, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_6", [56, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_7", [6, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_8", [64, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_9", [32, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_10", [4, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_11", [16, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_12", [2, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_13", [1, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_20", [7, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI228_34", [255, 0, 0, 0, 0, 0, 0, 0])]

/-- The constants that only Prove reads, part 1. -/
def proveTables1 : List (Label × List UInt8) := [
  (".LCPI228_3", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
  (".LCPI228_33", [1, 0, 0, 0]),
  (".LCPI228_35", [1]),
  (".LCPI228_36", [2]),
  (".LCPI228_37", [4]),
  (".LCPI228_38", [8]),
  (".LCPI228_39", [15]),
  (".LCPI231_0", [64, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
      0]),
  (".LCPI231_2", [0, 11, 242, 249, 10, 1, 248, 243, 12, 7, 254, 245, 6, 13, 244, 255, 0, 11, 242, 249, 10, 1, 248,
      243, 12, 7, 254, 245, 6, 13, 244, 255]),
  (".LCPI231_3", [0, 218, 158, 68, 110, 180, 240, 42, 70, 156, 216, 2, 40, 242, 182, 108, 0, 218, 158, 68, 110, 180,
      240, 42, 70, 156, 216, 2, 40, 242, 182, 108]),
  (".LCPI231_4", [0, 220, 126, 162, 84, 136, 42, 246, 252, 32, 130, 94, 168, 116, 214, 10, 0, 220, 126, 162, 84,
      136, 42, 246, 252, 32, 130, 94, 168, 116, 214, 10]),
  (".LCPI231_5", [0, 200, 112, 184, 134, 78, 246, 62, 22, 222, 102, 174, 144, 88, 224, 40, 0, 200, 112, 184, 134,
      78, 246, 62, 22, 222, 102, 174, 144, 88, 224, 40]),
  (".LCPI231_7", [0, 197, 121, 188, 78, 139, 55, 242, 116, 177, 13, 200, 58, 255, 67, 134, 0, 197, 121, 188, 78,
      139, 55, 242, 116, 177, 13, 200, 58, 255, 67, 134]),
  (".LCPI231_8", [0, 87, 28, 75, 190, 233, 162, 245, 82, 5, 78, 25, 236, 187, 240, 167, 0, 87, 28, 75, 190, 233,
      162, 245, 82, 5, 78, 25, 236, 187, 240, 167]),
  (".LCPI231_9", [0, 124, 158, 226, 20, 104, 138, 246, 60, 64, 162, 222, 40, 84, 182, 202, 0, 124, 158, 226, 20,
      104, 138, 246, 60, 64, 162, 222, 40, 84, 182, 202]),
  (".LCPI231_10", [0, 252, 87, 171, 115, 143, 36, 216, 138, 118, 221, 33, 249, 5, 174, 82, 0, 252, 87, 171, 115,
      143, 36, 216, 138, 118, 221, 33, 249, 5, 174, 82]),
  (".LCPI231_12", [0, 64, 127, 63, 75, 11, 52, 116, 114, 50, 13, 77, 57, 121, 70, 6, 0, 64, 127, 63, 75, 11, 52,
      116, 114, 50, 13, 77, 57, 121, 70, 6]),
  (".LCPI231_13", [0, 83, 29, 78, 4, 87, 25, 74, 120, 43, 101, 54, 124, 47, 97, 50, 0, 83, 29, 78, 4, 87, 25, 74,
      120, 43, 101, 54, 124, 47, 97, 50]),
  (".LCPI231_14", [0, 9, 16, 25, 31, 22, 15, 6, 33, 40, 49, 56, 62, 55, 46, 39, 0, 9, 16, 25, 31, 22, 15, 6, 33, 40,
      49, 56, 62, 55, 46, 39]),
  (".LCPI231_15", [0, 76, 119, 59, 24, 84, 111, 35, 129, 205, 246, 186, 153, 213, 238, 162, 0, 76, 119, 59, 24, 84,
      111, 35, 129, 205, 246, 186, 153, 213, 238, 162]),
  (".LCPI231_18", [16, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0,
      0]),
  (".LCPI231_19", [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI231_24", [0, 1, 8, 9, 0, 1, 8, 9, 2, 3, 10, 11, 2, 3, 10, 11, 20, 21, 28, 29, 20, 21, 28, 29, 22, 23, 30,
      31, 22, 23, 30, 31]),
  (".LCPI231_6", [255, 0]),
  (".LCPI231_11", [0, 255]),
  (".LCPI231_25", [15]),
  (".LCPI231_16", [177, 185, 177, 0, 0, 0, 0, 0]),
  (".LCPI231_21", [15, 15, 15, 15, 15, 15, 15, 15]),
  (".LCPI231_22", [51, 51, 51, 51, 51, 51, 51, 51]),
  (".LCPI231_23", [85, 85, 85, 85, 85, 85, 85, 85]),
  (".LCPI231_17", [48, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI236_1", [0, 11, 242, 249, 10, 1, 248, 243, 12, 7, 254, 245, 6, 13, 244, 255, 0, 11, 242, 249, 10, 1, 248,
      243, 12, 7, 254, 245, 6, 13, 244, 255])]

/-- The constants that only Prove reads, part 2. -/
def proveTables2 : List (Label × List UInt8) := [
  (".LCPI236_2", [0, 218, 158, 68, 110, 180, 240, 42, 70, 156, 216, 2, 40, 242, 182, 108, 0, 218, 158, 68, 110, 180,
      240, 42, 70, 156, 216, 2, 40, 242, 182, 108]),
  (".LCPI236_3", [0, 220, 126, 162, 84, 136, 42, 246, 252, 32, 130, 94, 168, 116, 214, 10, 0, 220, 126, 162, 84,
      136, 42, 246, 252, 32, 130, 94, 168, 116, 214, 10]),
  (".LCPI236_4", [0, 200, 112, 184, 134, 78, 246, 62, 22, 222, 102, 174, 144, 88, 224, 40, 0, 200, 112, 184, 134,
      78, 246, 62, 22, 222, 102, 174, 144, 88, 224, 40]),
  (".LCPI236_6", [0, 197, 121, 188, 78, 139, 55, 242, 116, 177, 13, 200, 58, 255, 67, 134, 0, 197, 121, 188, 78,
      139, 55, 242, 116, 177, 13, 200, 58, 255, 67, 134]),
  (".LCPI236_7", [0, 87, 28, 75, 190, 233, 162, 245, 82, 5, 78, 25, 236, 187, 240, 167, 0, 87, 28, 75, 190, 233,
      162, 245, 82, 5, 78, 25, 236, 187, 240, 167]),
  (".LCPI236_8", [0, 124, 158, 226, 20, 104, 138, 246, 60, 64, 162, 222, 40, 84, 182, 202, 0, 124, 158, 226, 20,
      104, 138, 246, 60, 64, 162, 222, 40, 84, 182, 202]),
  (".LCPI236_9", [0, 252, 87, 171, 115, 143, 36, 216, 138, 118, 221, 33, 249, 5, 174, 82, 0, 252, 87, 171, 115, 143,
      36, 216, 138, 118, 221, 33, 249, 5, 174, 82]),
  (".LCPI236_11", [0, 64, 127, 63, 75, 11, 52, 116, 114, 50, 13, 77, 57, 121, 70, 6, 0, 64, 127, 63, 75, 11, 52,
      116, 114, 50, 13, 77, 57, 121, 70, 6]),
  (".LCPI236_12", [0, 83, 29, 78, 4, 87, 25, 74, 120, 43, 101, 54, 124, 47, 97, 50, 0, 83, 29, 78, 4, 87, 25, 74,
      120, 43, 101, 54, 124, 47, 97, 50]),
  (".LCPI236_13", [0, 9, 16, 25, 31, 22, 15, 6, 33, 40, 49, 56, 62, 55, 46, 39, 0, 9, 16, 25, 31, 22, 15, 6, 33, 40,
      49, 56, 62, 55, 46, 39]),
  (".LCPI236_14", [0, 76, 119, 59, 24, 84, 111, 35, 129, 205, 246, 186, 153, 213, 238, 162, 0, 76, 119, 59, 24, 84,
      111, 35, 129, 205, 246, 186, 153, 213, 238, 162]),
  (".LCPI236_5", [255, 0]),
  (".LCPI236_10", [0, 255]),
  (".LCPI236_15", [15]),
  (".LCPI239_1", [15]),
  (".LCPI240_0", [192, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI240_1", [64, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0,
      0, 0]),
  (".LCPI240_2", [192, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 64, 2, 0, 0, 0, 0, 0, 0]),
  (".LCPI240_3", [0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 0, 0, 192, 1, 0, 0, 0, 0, 0,
      0]),
  (".LCPI240_4", [192, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 64, 3, 0, 0, 0, 0, 0, 0]),
  (".LCPI240_5", [64, 2, 0, 0, 0, 0, 0, 0, 64, 1, 0, 0, 0, 0, 0, 0, 64, 1, 0, 0, 0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 0,
      0]),
  (".LCPI240_6", [128, 2, 0, 0, 0, 0, 0, 0, 192, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 64, 4, 0, 0, 0, 0, 0,
      0]),
  (".LCPI240_7", [64, 3, 0, 0, 0, 0, 0, 0, 128, 3, 0, 0, 0, 0, 0, 0, 128, 3, 0, 0, 0, 0, 0, 0, 128, 2, 0, 0, 0, 0,
      0, 0]),
  (".LCPI240_8", [192, 4, 0, 0, 0, 0, 0, 0, 192, 3, 0, 0, 0, 0, 0, 0, 192, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0,
      0]),
  (".LCPI240_9", [64, 4, 0, 0, 0, 0, 0, 0, 128, 4, 0, 0, 0, 0, 0, 0, 128, 4, 0, 0, 0, 0, 0, 0, 192, 4, 0, 0, 0, 0,
      0, 0]),
  (".LCPI240_10", [192, 5, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0]),
  (".LCPI240_11", [64, 5, 0, 0, 0, 0, 0, 0, 128, 5, 0, 0, 0, 0, 0, 0, 128, 5, 0, 0, 0, 0, 0, 0, 192, 5, 0, 0, 0, 0,
      0, 0]),
  (".LCPI241_0", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
  (".LCPI256_8", [170, 0, 170, 0, 170, 0, 170, 0]),
  (".LCPI256_9", [204, 204, 0, 0, 204, 204, 0, 0]),
  (".LCPI256_10", [240, 240, 240, 240, 0, 0, 0, 0]),
  (".LCPI256_12", [15])]

/-- The constants that only Prove reads, part 3. -/
def proveTables3 : List (Label × List UInt8) := [
  (".LCPI325_2", [0, 0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI325_8", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
  (".LCPI325_3", [63, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI325_4", [1, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI325_5", [6, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI325_6", [36, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 44, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI325_7", [59, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 73, 0, 0, 0, 0, 0, 0, 0, 137, 0, 0, 0, 0, 0, 0,
      0]),
  (".LCPI327_0", [0, 0, 0, 0, 0, 0, 0, 128]),
  (".LCPI327_1", [1, 0, 0, 0, 0, 0, 0, 128]),
  (".LCPI327_4", [64, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_14", [73, 0, 0, 0, 0, 0, 0, 128]),
  (".LCPI327_15", [86, 0, 0, 0, 0, 0, 0, 128]),
  (".LCPI327_16", [77, 255, 255, 255, 255, 255, 255, 255]),
  (".LCPI327_17", [168, 255, 255, 255, 255, 255, 255, 127]),
  (".LCPI327_19", [32, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_20", [63, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_21", [1, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_2", [4, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_3", [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15]),
  (".LCPI327_6", [28, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_7", [24, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_8", [20, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_9", [16, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_10", [12, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0,
      0]),
  (".LCPI327_11", [8, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_12", [4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_13", [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI327_18", [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8,
      7, 6, 5, 4, 3, 2, 1]),
  (".LCPI327_5", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI469_0", [8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]),
  (".LCPI739_0", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
  (".LCPI740_0", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195])]

/-- The constants that only Prove reads, part 4. -/
def proveTables4 : List (Label × List UInt8) := [
  (".LCPI765_0", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
  (".LCPI1159_0", [34, 34, 34, 34, 34, 34, 34, 34, 17, 17, 17, 17, 17, 17, 17, 17]),
  (".LCPI1159_1", [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]),
  (".LCPI1159_2", [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]),
  (".LCPI1159_3", [0, 128, 64, 192, 32, 160, 96, 224, 16, 144, 80, 208, 48, 176, 112, 240]),
  (".LCPI1159_4", [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]),
  (".LCPI1159_5", [136, 136, 136, 136, 136, 136, 136, 136, 34, 34, 34, 34, 34, 34, 34, 34]),
  (".LCPI1159_6", [17, 17, 17, 17, 17, 17, 17, 17, 68, 68, 68, 68, 68, 68, 68, 68]),
  (".LCPI1159_9", [136, 136, 136, 136, 136, 136, 136, 136, 136, 136, 136, 136, 136, 136, 136, 136]),
  (".LCPI1159_7", [68, 68, 68, 68, 68, 68, 68, 68, 136, 136, 136, 136, 136, 136, 136, 136, 34, 34, 34, 34, 34, 34,
      34, 34, 17, 17, 17, 17, 17, 17, 17, 17]),
  (".LCPI1159_8", [17, 17, 17, 17, 17, 17, 17, 17, 34, 34, 34, 34, 34, 34, 34, 34, 136, 136, 136, 136, 136, 136,
      136, 136, 68, 68, 68, 68, 68, 68, 68, 68])]

/-- The constants that only Prove reads. -/
def proveTables : List (Label × List UInt8) :=
  proveTables0 ++ proveTables1 ++ proveTables2 ++ proveTables3 ++ proveTables4

/-- The alignments of the constants that only Prove reads, part 0. -/
def proveAligns0 : List (Label × Nat) := [
  (".LCPI205_0", 32),
  (".LCPI228_0", 32),
  (".LCPI228_22", 32),
  (".LCPI228_23", 32),
  (".LCPI228_3", 16),
  (".LCPI231_2", 32),
  (".LCPI231_3", 32),
  (".LCPI231_4", 32),
  (".LCPI231_5", 32),
  (".LCPI231_7", 32),
  (".LCPI231_8", 32),
  (".LCPI231_9", 32),
  (".LCPI231_10", 32),
  (".LCPI231_12", 32),
  (".LCPI231_13", 32),
  (".LCPI231_14", 32),
  (".LCPI231_15", 32),
  (".LCPI231_18", 32),
  (".LCPI231_19", 32),
  (".LCPI231_24", 32),
  (".LCPI231_17", 16),
  (".LCPI236_1", 32),
  (".LCPI236_2", 32),
  (".LCPI236_3", 32),
  (".LCPI236_4", 32),
  (".LCPI236_6", 32),
  (".LCPI236_7", 32),
  (".LCPI236_8", 32),
  (".LCPI236_9", 32),
  (".LCPI236_11", 32),
  (".LCPI236_12", 32),
  (".LCPI236_13", 32)]

/-- The alignments of the constants that only Prove reads, part 1. -/
def proveAligns1 : List (Label × Nat) := [
  (".LCPI236_14", 32),
  (".LCPI240_0", 32),
  (".LCPI240_1", 32),
  (".LCPI240_2", 32),
  (".LCPI240_3", 32),
  (".LCPI240_4", 32),
  (".LCPI240_5", 32),
  (".LCPI240_6", 32),
  (".LCPI240_7", 32),
  (".LCPI240_8", 32),
  (".LCPI240_9", 32),
  (".LCPI240_10", 32),
  (".LCPI240_11", 32),
  (".LCPI241_0", 16),
  (".LCPI325_2", 16),
  (".LCPI325_8", 16),
  (".LCPI325_5", 32),
  (".LCPI325_6", 32),
  (".LCPI325_7", 32),
  (".LCPI327_2", 32),
  (".LCPI327_5", 16),
  (".LCPI469_0", 32),
  (".LCPI739_0", 16),
  (".LCPI740_0", 16),
  (".LCPI765_0", 16),
  (".LCPI1159_0", 16),
  (".LCPI1159_1", 16),
  (".LCPI1159_2", 16),
  (".LCPI1159_3", 16),
  (".LCPI1159_4", 16),
  (".LCPI1159_8", 32)]

/-- The alignments of the constants that only Prove reads. -/
def proveAligns : List (Label × Nat) :=
  proveAligns0 ++ proveAligns1

/-- The jump tables that only Prove reads, part 0. -/
def proveJumps0 : List (Label × List Label) := [
  (".LJTI32_0", [".LLeanvmProverProve_26", ".LLeanvmProverProve_51", ".LLeanvmProverProve_48",
      ".LLeanvmProverProve_49", ".LLeanvmProverProve_50"]),
  (".LJTI236_0", [".LSkipClmulSkipBlockClosure1_122", ".LSkipClmulSkipBlockClosure1_121",
      ".LSkipClmulSkipBlockClosure1_120", ".LSkipClmulSkipBlockClosure1_124"]),
  (".LJTI236_1", [".LSkipClmulSkipBlockClosure1_142", ".LSkipClmulSkipBlockClosure1_141",
      ".LSkipClmulSkipBlockClosure1_139", ".LSkipClmulSkipBlockClosure1_138"]),
  (".LJTI383_0", [".LLeafPushTerms_11", ".LLeafPushTerms_1", ".LLeafPushTerms_2", ".LLeafPushTerms_3",
      ".LLeafPushTerms_4", ".LLeafPushTerms_7", ".LLeafPushTerms_8"]),
  (".LJTI386_0", [".LLeafAccumulateForm_8", ".LLeafAccumulateForm_11", ".LLeafAccumulateForm_14",
      ".LLeafAccumulateForm_1", ".LLeafAccumulateForm_4", ".LLeafAccumulateForm_4", ".LLeafAccumulateForm_5"]),
  (".LJTI469_0", [".LLayoutOffsetCoords_5", ".LLayoutOffsetCoords_6", ".LLayoutOffsetCoords_7",
      ".LLayoutOffsetCoords_3", ".LLayoutOffsetCoords_3", ".LLayoutOffsetCoords_8"]),
  (".LJTI627_0", [".LRunClosure0_20", ".LRunClosure0_56", ".LRunClosure0_55", ".LRunClosure0_20"]),
  (".LJTI664_0", [".LProjectClosure0_61", ".LProjectClosure0_209", ".LProjectClosure0_109", ".LProjectClosure0_159"]),
  (".LJTI1183_0", [".LLayoutValueColumn_5", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_14", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_17", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_20", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_23", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
      ".LLayoutValueColumn_29", ".LLayoutValueColumn_26", ".LLayoutValueColumn_29", ".LLayoutValueColumn_9"])]

/-- The jump tables that only Prove reads. -/
def proveJumps : List (Label × List Label) :=
  proveJumps0

/-- The vtables' words that only Prove reads, part 0. -/
def proveSlots0 : List (Label × Nat × Label) := [
  (".Lanon.0e00032d7fdf1d0fe2533a7209ff0aa2.12", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuardINtNtB4_6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB4_3any3AnyNtNtB4_6marker4SendEL_EEEEECs1Q\
      7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.0e00032d7fdf1d0fe2533a7209ff0aa2.12", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.0e00032d7fdf1d0fe2533a7209ff0aa2.14", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuarduEEECs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.0e00032d7fdf1d0fe2533a7209ff0aa2.14", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.2", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTINtNtCsgFX3jaOk65H_5alloc5boxed3BoxNtNtCsgcXrHLfkoV6_21k\
      eccak_gkr_x86v3clmul10skip_clmul9SkipBlockEINtNtBU_3vec3VecAyj7_EENCINvB9_21map_reduce_with_stateBP_B2q_NCNvMs\
      0_NtB1s_6proverNtB3x_5Layer9skip_sumss_0NCB3r_s0_0NCB3r_s1_0NCB3r_s2_0E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8fun\
      ction6FnOnceTjjEE9call_once6vtableB1s_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.2", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTINtNtCsgFX3jaOk65H_5alloc5boxed3BoxNtNtCsgcXrHLfkoV6_21keccak\
      _gkr_x86v3clmul10skip_clmul9SkipBlockEINtNtBP_3vec3VecAyj7_EENCINvB4_21map_reduce_with_stateBK_B2l_NCNvMs0_NtB\
      1n_6proverNtB3s_5Layer9skip_sumss_0NCB3m_s0_0NCB3m_s1_0NCB3m_s2_0E0Es_0B1n_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.2", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTINtNtCsgFX3jaOk65H_5alloc5boxed3BoxNtNtCsgcXrHLfkoV6_21keccak\
      _gkr_x86v3clmul10skip_clmul9SkipBlockEINtNtBP_3vec3VecAyj7_EENCINvB4_21map_reduce_with_stateBK_B2l_NCNvMs0_NtB\
      1n_6proverNtB3s_5Layer9skip_sumss_0NCB3m_s0_0NCB3m_s1_0NCB3m_s2_0E0Es_0B1n_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.7", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaOk65H_5alloc3vec3VecANtNtCsgcXrHLfkoV6_21k\
      eccak_gkr_x86v3clmul6prover4Partj640_EIBR_AB1o_jc0_EEIBR_NtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2\
      _64x313F192UnreducedEENCINvB9_21map_reduce_with_stateBP_B2A_NCNvMs0_B1q_NtB1q_5Layer21pack_products_buckets0NC\
      B4v_s_0NCB4v_s0_0NCB4v_s1_0E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB1s_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.7", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaOk65H_5alloc3vec3VecANtNtCsgcXrHLfkoV6_21keccak\
      _gkr_x86v3clmul6prover4Partj640_EIBM_AB1j_jc0_EEIBM_NtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x3\
      13F192UnreducedEENCINvB4_21map_reduce_with_stateBK_B2v_NCNvMs0_B1l_NtB1l_5Layer21pack_products_buckets0NCB4q_s\
      _0NCB4q_s0_0NCB4q_s1_0E0Es_0B1n_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.7", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaOk65H_5alloc3vec3VecANtNtCsgcXrHLfkoV6_21keccak\
      _gkr_x86v3clmul6prover4Partj640_EIBM_AB1j_jc0_EEIBM_NtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x3\
      13F192UnreducedEENCINvB4_21map_reduce_with_stateBK_B2v_NCNvMs0_B1l_NtB1l_5Layer21pack_products_buckets0NCB4q_s\
      _0NCB4q_s0_0NCB4q_s1_0E0Es_0B1n_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.8", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaOk65H_5alloc3vec3VecyEBQ_ENtNtCsgcXrHLfkoV\
      6_21keccak_gkr_x86v3clmul6prover4SumsENCINvB9_21map_reduce_with_stateBP_B1t_NCINvMs3_B1v_NtB1v_5Round4passBQ_N\
      CNvMs0_B1v_NtB1v_5Layer5tables0_0NCB3w_s2_0E0NvYB1t_NtNtCskADBYZwJmSU_4core7default7Default7defaultNCB2Z_s_0Nv\
      Ms1_B1v_B1t_5mergeE0Es_0INtNtNtB4p_3ops8function6FnOnceTjjEE9call_once6vtableB1x_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.8", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaOk65H_5alloc3vec3VecyEBL_ENtNtCsgcXrHLfkoV6_21k\
      eccak_gkr_x86v3clmul6prover4SumsENCINvB4_21map_reduce_with_stateBK_B1o_NCINvMs3_B1q_NtB1q_5Round4passBL_NCNvMs\
      0_B1q_NtB1q_5Layer5tables0_0NCB3r_s2_0E0NvYB1o_NtNtCskADBYZwJmSU_4core7default7Default7defaultNCB2U_s_0NvMs1_B\
      1q_B1o_5mergeE0Es_0B1s_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.8", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaOk65H_5alloc3vec3VecyEBL_ENtNtCsgcXrHLfkoV6_21k\
      eccak_gkr_x86v3clmul6prover4SumsENCINvB4_21map_reduce_with_stateBK_B1o_NCINvMs3_B1q_NtB1q_5Round4passBL_NCNvMs\
      0_B1q_NtB1q_5Layer5tables0_0NCB3r_s2_0E0NvYB1o_NtNtCskADBYZwJmSU_4core7default7Default7defaultNCB2U_s_0NvMs1_B\
      1q_B1o_5mergeE0Es_0B1s_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.9", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTuINtNtCsgFX3jaOk65H_5alloc3vec3VecyEENtNtCsgcXrHLfkoV6_\
      21keccak_gkr_x86v3clmul6prover4SumsENCINvB9_21map_reduce_with_stateBP_B1r_NCINvMs3_B1t_NtB1t_5Round4passuNCNvB\
      30_4folds1_0NCB3s_s0_0E0NvYB1r_NtNtCskADBYZwJmSU_4core7default7Default7defaultNCB2X_s_0NvMs1_B1t_B1r_5mergeE0E\
      s_0INtNtNtB44_3ops8function6FnOnceTjjEE9call_once6vtableB1v_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.9", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTuINtNtCsgFX3jaOk65H_5alloc3vec3VecyEENtNtCsgcXrHLfkoV6_21kec\
      cak_gkr_x86v3clmul6prover4SumsENCINvB4_21map_reduce_with_stateBK_B1m_NCINvMs3_B1o_NtB1o_5Round4passuNCNvB2V_4f\
      olds1_0NCB3n_s0_0E0NvYB1m_NtNtCskADBYZwJmSU_4core7default7Default7defaultNCB2S_s_0NvMs1_B1o_B1m_5mergeE0Es_0B1\
      q_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.9", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTuINtNtCsgFX3jaOk65H_5alloc3vec3VecyEENtNtCsgcXrHLfkoV6_21kec\
      cak_gkr_x86v3clmul6prover4SumsENCINvB4_21map_reduce_with_stateBK_B1m_NCINvMs3_B1o_NtB1o_5Round4passuNCNvB2V_4f\
      olds1_0NCB3n_s0_0E0NvYB1m_NtNtCskADBYZwJmSU_4core7default7Default7defaultNCB2S_s_0NvMs1_B1o_B1m_5mergeE0Es_0B1\
      q_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.10", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuINtNtCsgFX3jaOk65H_5alloc3vec3VecANtNtNtCs7VU6Pm764Vb_2\
      1primitives_x86v3clmul5field8gf2_64x313F192Unreducedj40_EENCINvB9_21map_reduce_with_stateuBQ_NCINvB9_11fold_re\
      duceBQ_NCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open11slot_slices0NCB3E_s_0NCB3E_s0_0E0RB3C_NCB3g_s_0B4L_E0\
      Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB3I_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.10", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuINtNtCsgFX3jaOk65H_5alloc3vec3VecANtNtNtCs7VU6Pm764Vb_21prim\
      itives_x86v3clmul5field8gf2_64x313F192Unreducedj40_EENCINvB4_21map_reduce_with_stateuBL_NCINvB4_11fold_reduceB\
      L_NCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open11slot_slices0NCB3z_s_0NCB3z_s0_0E0RB3x_NCB3b_s_0B4G_E0Es_0B\
      3D_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.10", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuINtNtCsgFX3jaOk65H_5alloc3vec3VecANtNtNtCs7VU6Pm764Vb_21prim\
      itives_x86v3clmul5field8gf2_64x313F192Unreducedj40_EENCINvB4_21map_reduce_with_stateuBL_NCINvB4_11fold_reduceB\
      L_NCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open11slot_slices0NCB3z_s_0NCB3z_s0_0E0RB3x_NCB3b_s_0B4G_E0Es_0B\
      3D_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.13", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_\
      64x313F192UnreducedBR_EENCINvB9_21map_reduce_with_stateuBQ_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open13\
      rows_and_sumsNCINvB2L_13step_sumcheckNCNvB2L_4opens_0E0E0NCB2I_s_0NCINvB9_21map_reduce_chunks_mutINtNtNtCskADB\
      YZwJmSU_4core3mem12maybe_uninit11MaybeUninitANtBT_4F192j4_EKj1_uBQ_B2G_B4q_NCB2I_s0_0NCB2I_s1_0E0B6E_E0Es_0INt\
      NtNtB5b_3ops8function6FnOnceTjjEE9call_once6vtableB2N_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.13", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x31\
      3F192UnreducedBM_EENCINvB4_21map_reduce_with_stateuBL_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open13rows_\
      and_sumsNCINvB2G_13step_sumcheckNCNvB2G_4opens_0E0E0NCB2D_s_0NCINvB4_21map_reduce_chunks_mutINtNtNtCskADBYZwJm\
      SU_4core3mem12maybe_uninit11MaybeUninitANtBO_4F192j4_EKj1_uBL_B2B_B4l_NCB2D_s0_0NCB2D_s1_0E0B6z_E0Es_0B2I_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.13", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x31\
      3F192UnreducedBM_EENCINvB4_21map_reduce_with_stateuBL_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open13rows_\
      and_sumsNCINvB2G_13step_sumcheckNCNvB2G_4opens_0E0E0NCB2D_s_0NCINvB4_21map_reduce_chunks_mutINtNtNtCskADBYZwJm\
      SU_4core3mem12maybe_uninit11MaybeUninitANtBO_4F192j4_EKj1_uBL_B2B_B4l_NCB2D_s0_0NCB2D_s1_0E0B6z_E0Es_0B2I_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.14", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_\
      64x313F192UnreducedBR_EENCINvB9_21map_reduce_with_stateuBQ_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open13\
      rows_and_sumsNCNvB2L_4opens_0E0NCB2I_s_0NCINvB9_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_u\
      ninit11MaybeUninitANtBT_4F192j4_EKj1_uBQ_B2G_B40_NCB2I_s0_0NCB2I_s1_0E0B6e_E0Es_0INtNtNtB4L_3ops8function6FnOn\
      ceTjjEE9call_once6vtableB2N_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.14", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x31\
      3F192UnreducedBM_EENCINvB4_21map_reduce_with_stateuBL_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open13rows_\
      and_sumsNCNvB2G_4opens_0E0NCB2D_s_0NCINvB4_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit\
      11MaybeUninitANtBO_4F192j4_EKj1_uBL_B2B_B3V_NCB2D_s0_0NCB2D_s1_0E0B69_E0Es_0B2I_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.14", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x31\
      3F192UnreducedBM_EENCINvB4_21map_reduce_with_stateuBL_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open13rows_\
      and_sumsNCNvB2G_4opens_0E0NCB2D_s_0NCINvB4_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit\
      11MaybeUninitANtBO_4F192j4_EKj1_uBL_B2B_B3V_NCB2D_s0_0NCB2D_s1_0E0B69_E0Es_0B2I_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.15", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_11map_collectNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul8bit\
      _fold7BitFoldNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_sumsKj1_Es_0E0E0INtNtNtCskADBYZwJmSU_4core\
      3ops8function6FnOnceTjjEE9call_once6vtableB23_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.15", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul8bit_fold\
      7BitFoldNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_sumsKj1_Es_0E0E0B1Y_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.15", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul8bit_fold\
      7BitFoldNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_sumsKj1_Es_0E0E0B1Y_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.17", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutANtNtNtCs7VU6Pm764Vb_21primitives_x86\
      v3clmul5field8gf2_64x34F192j1_KB2a_NCINvB9_10chunks_mutB18_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9s\
      tep_sumsKB2a_Es0_0E0E0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB2N_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.17", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clm\
      ul5field8gf2_64x34F192j1_KB25_NCINvB4_10chunks_mutB13_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_s\
      umsKB25_Es0_0E0E0E0B2I_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.17", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clm\
      ul5field8gf2_64x34F192j1_KB25_NCINvB4_10chunks_mutB13_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_s\
      umsKB25_Es0_0E0E0E0B2I_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.19", 24,
    "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtBN_7Witne\
      ss14from_committeds_0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableBP_")]

/-- The vtables' words that only Prove reads, part 1. -/
def proveSlots1 : List (Label × Nat × Label) := [
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.19", 32,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtBI_7Witness14f\
      rom_committeds_0E0BK_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.19", 40,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtBI_7Witness14f\
      rom_committeds_0E0BK_"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.165", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuardINtNtB4_6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB4_3any3AnyNtNtB4_6marker4SendEL_EEEEECs1Q\
      7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.165", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.166", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuarduEEECs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.1c3fde9392cb6b7d548c96c127253740.166", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.8452a034753561ef8dfe2924a1481160.234", 24,
    "_RNvXsv_NtCskADBYZwJmSU_4core5arrayNtB5_17TryFromSliceErrorNtNtB7_3fmt5Debug3fmt"),
  (".Lanon.8452a034753561ef8dfe2924a1481160.235", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuardINtNtB4_6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB4_3any3AnyNtNtB4_6marker4SendEL_EEEEECs1Q\
      7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.8452a034753561ef8dfe2924a1481160.235", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.8452a034753561ef8dfe2924a1481160.237", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuarduEEECs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.8452a034753561ef8dfe2924a1481160.237", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.8452a034753561ef8dfe2924a1481160.238", 24,
    "_RNvXsZ_NtNtCskADBYZwJmSU_4core3fmt3numjNtB7_5Debug3fmt.298"),
  (".Lanon.b200fe83cd96b2f76967ecd9681daf6d.29", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuardINtNtB4_6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB4_3any3AnyNtNtB4_6marker4SendEL_EEEEECs1Q\
      7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.b200fe83cd96b2f76967ecd9681daf6d.29", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.b200fe83cd96b2f76967ecd9681daf6d.31", 0,
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync6poison11PoisonErrorINtNtBE_5mutex10Mute\
      xGuarduEEECs1Q7I9Pn6ABD_14pcs_x86v3clmul"),
  (".Lanon.b200fe83cd96b2f76967ecd9681daf6d.31", 24,
    "_RNvXs_NtNtCs8ZKwes1zzDd_3std4sync6poisonINtB4_11PoisonErrorINtNtB4_5mutex10MutexGuardINtNtCskADBYZwJmSU_4core\
      6option6OptionINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDNtNtB1q_3any3AnyNtNtB1q_6marker4SendEL_EEEENtNtB1q_3fmt5Debu\
      g3fmtCs1Q7I9Pn6ABD_14pcs_x86v3clmul")]

/-- The vtables' words that only Prove reads. -/
def proveSlots : List (Label × Nat × Label) :=
  proveSlots0 ++ proveSlots1

/-- **The objects that only Prove reads** and no other list of the package names. -/
def proveObjects : Image where
  tables := proveTables
  aligns := proveAligns
  slots := proveSlots
  jumps := proveJumps

end

end ProverAsm.Contract.Prove.EntryImage
