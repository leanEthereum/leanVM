module

public import Elf.X64.Sym.Exec

/-!
# `gkr::products_into`: the tail's body, instruction by instruction

The values of the tail's body (lines 98193 to 98291 of the pinned `prover-x86v3clmul.s`), each built
by the symbolic executor's own lane functions: `mNNN` the lanes a vector instruction leaves, `gNNN`
the value a general register gets. `wB_writes` (`ProductsInto.B`) checks that the body's stored
words are `g099` and `m087`'s lanes; `ProductsInto.TailMul` evaluates them.
-/

namespace ProverAsm.Bus.X64.ProductsInto.TailMul

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `.LCPI308_0` in `ymm0`: ghosts 30 to 33 (`tblV`). -/
def tblL : List Sym := [.var 30, .var 31, .var 32, .var 33]

def m001 : List Sym := [Sym.load 5 48 8]
def m002 : List Sym := [Sym.load 5 0 8]
def m003 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (insLane m002 m001 1#8)))
def m004 : List Sym := [Sym.load 5 56 8]
def m005 : List Sym := [Sym.load 5 8 8]
def m006 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (insLane m005 m004 1#8)))
def m007 : List Sym := [Sym.load 5 64 8]
def m008 : List Sym := [Sym.load 5 16 8]
def m009 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (insLane m008 m007 1#8)))
def m010 : List Sym := [Sym.load 5 72 8]
def m011 : List Sym := [Sym.load 5 24 8]
def m012 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (insLane m011 m010 1#8)))
def m013 : List Sym := [Sym.load 5 80 8]
def m014 : List Sym := [Sym.load 5 32 8]
def m015 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (insLane m014 m013 1#8)))
def m016 : List Sym := [Sym.load 5 88 8]
def m017 : List Sym := [Sym.load 5 40 8]
def m018 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (insLane m017 m016 1#8)))
def m019 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (clmulLane m003 m012 0#8)))
def m020 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (clmulLane m006 m015 0#8)))
def m021 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (clmulLane m009 m018 0#8)))
def m022 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m003 m006))
def m023 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m015 m012))
def m024 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (clmulLane m022 m023 0#8)))
def m025 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m003 m009))
def m026 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m018 m012))
def m027 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (clmulLane m025 m026 0#8)))
def m028 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m006 m009))
def m029 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m018 m015))
def m030 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (clmulLane m028 m029 0#8)))
def m031 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m030 m019))
def m032 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m021 m020))
def m033 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m032 m031))
def m034 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m024 m031))
def m035 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m020 m019))
def m036 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m035 m027))
def m037 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (unpackLane false m033 m034)))
def m038 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (unpackLane true m033 m034)))
def m039 : List Sym := mkLanes 4 (vlaneAt (mapL 4 (shrLane 60) m038))
def m040 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (shufLaneSym tblL m039)))
def m041 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m037 m040))
def m042 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .add .W64) m038 m038))
def m043 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m042 m038))
def m044 : List Sym := mkLanes 4 (vlaneAt (mapL 4 (shlLane 3) m043))
def m045 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m041 m044))
def m046 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m045 m043))
def m047 : List Sym := mkLanes 4 (vlaneAt (ofDwords 4 fun i => dword m036 (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)))
def m048 : List Sym := mkLanes 4 (vlaneAt (mapL 4 (shrLane 60) m047))
def m049 : List Sym := mkLanes 4 (vlaneAt (mkLanes 4 (shufLaneSym tblL m048)))
def m050 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .add .W64) m047 m047))
def m051 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m050 m047))
def m052 : List Sym := mkLanes 4 (vlaneAt (mapL 4 (shlLane 3) m051))
def m053 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m049 m036))
def m054 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m052 m053))
def m055 : List Sym := mkLanes 4 (vlaneAt (zipL 4 (mkBin .xor .W64) m054 m051))
def m056 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun i => vlaneAt (mkLanes 4 (vlaneAt m046)) (2 * (1 % 2) + i)))
def m057 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ => vlaneAt m046 0))
def m058 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m046 m057))
def m059 : List Sym := mkLanes 2 (vlaneAt (ofDwords 2 fun i => dword m056 (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)))
def m060 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m059 m056))
def m061 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane m058 m060 1#8)))
def m062 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun i => vlaneAt (mkLanes 4 (vlaneAt m055)) (2 * (1 % 2) + i)))
def m063 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ => vlaneAt m055 0))
def m064 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m063 m046))
def m065 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ => vlaneAt m062 0))
def m066 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m065 m056))
def m067 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane m046 m056 0#8)))
def m068 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane m046 m056 17#8)))
def m069 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane m064 m066 0#8)))
def m070 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane m064 m066 17#8)))
def m071 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane m055 m062 0#8)))
def m072 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m067 m070))
def m073 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m071 m068))
def m074 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m073 m072))
def m075 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m061 m072))
def m076 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m067 m068))
def m077 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m076 m069))
def m078 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane false m074 m075)))
def m079 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane true m074 m075)))
def m080 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) m079))
def m081 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym tblL m080)))
def m082 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m078 m081))
def m083 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .add .W64) m079 m079))
def m084 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m083 m079))
def m085 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shlLane 3) m084))
def m086 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m082 m085))
def m087 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) m086 m084))
def m088 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) m077))
def m089 : List Sym := mkLanes 2 (vlaneAt (ofDwords 2 fun i => dword m088 (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)))
def m090 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym tblL m089)))
def g091 : Sym := vlaneAt m077 (1 % 2)
def g092 : Sym := mkAdd64 (mkAdd64 (g091) (mkBin .mul .W64 g091 (.lit 1))) (.lit 0)
def g093 : Sym := mkBin .xor .W64 g091 g092
def g094 : Sym := mkAdd64 (mkAdd64 (Sym.lit 0) (mkBin .mul .W64 g093 (.lit 8))) (.lit 0)
def g095 : Sym := vlaneAt m090 0
def g096 : Sym := vlaneAt m077 0
def g097 : Sym := mkBin .xor .W64 g096 g095
def g098 : Sym := mkBin .xor .W64 g097 g094
def g099 : Sym := mkBin .xor .W64 g098 g093


end

end ProverAsm.Bus.X64.ProductsInto.TailMul
