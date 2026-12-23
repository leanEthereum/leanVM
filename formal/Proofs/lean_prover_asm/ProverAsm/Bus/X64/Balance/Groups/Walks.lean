module

public import ProverAsm.Bus.X64.Balance.Groups.Cuts
public import ProverAsm.Bus.X64.Balance.LeafChk
public import ProverAsm.Bus.X64.Balance.Dispatch.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Groups.Cuts
public meta import ProverAsm.Bus.X64.Balance.LeafChk
public meta import ProverAsm.Bus.X64.Balance.Dispatch.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s groups: the walks

The walk from each cut of the groups to the cuts it reaches (`cutsB`), and what their leaves are (`walkB`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

sym_walk w1798 := run code jumpTargets cutsB c1798.i c1798.S
sym_walk w1803 := run code jumpTargets cutsB c1803.i c1803.S
sym_walk w1817 := run code jumpTargets cutsB c1817.i c1817.S
sym_walk w1823 := run code jumpTargets cutsB c1823.i c1823.S
sym_walk w1827 := run code jumpTargets cutsB c1827.i c1827.S
sym_walk w1835 := run code jumpTargets cutsB c1835.i c1835.S
sym_walk w1836 := run code jumpTargets cutsB c1836.i c1836.S
sym_walk w1838 := run code jumpTargets cutsB c1838.i c1838.S
sym_walk w1846 := run code jumpTargets cutsB c1846.i c1846.S
sym_walk w1849 := run code jumpTargets cutsB c1849.i c1849.S
sym_walk w1853 := run code jumpTargets cutsB c1853.i c1853.S
sym_walk w1867 := run code jumpTargets cutsB c1867.i c1867.S
sym_walk w1868 := run code jumpTargets cutsB c1868.i c1868.S
sym_walk w1871 := run code jumpTargets cutsB c1871.i c1871.S
sym_walk w1884 := run code jumpTargets cutsB c1884.i c1884.S
sym_walk w1886 := run code jumpTargets cutsB c1886.i c1886.S
sym_walk w1887 := run code jumpTargets cutsB c1887.i c1887.S
sym_walk w1891 := run code jumpTargets cutsB c1891.i c1891.S
sym_walk w1896 := run code jumpTargets cutsB c1896.i c1896.S
sym_walk w1897 := run code jumpTargets cutsB c1897.i c1897.S
sym_walk w1904 := run code jumpTargets cutsB c1904.i c1904.S
sym_walk w1923 := run code jumpTargets cutsB c1923.i c1923.S
sym_walk w1924 := run code jumpTargets cutsB c1924.i c1924.S
sym_walk w1930 := run code jumpTargets cutsB c1930.i c1930.S
sym_walk w1931 := run code jumpTargets cutsB c1931.i c1931.S
sym_walk w1936 := run code jumpTargets cutsB c1936.i c1936.S
sym_walk w1958 := run code jumpTargets cutsB c1958.i c1958.S
sym_walk w1969 := run code jumpTargets cutsB c1969.i c1969.S
sym_walk w1970 := run code jumpTargets cutsB c1970.i c1970.S
sym_walk w1971 := run code jumpTargets cutsB c1971.i c1971.S
sym_walk w1974 := run code jumpTargets cutsB c1974.i c1974.S
sym_walk w1985 := run code jumpTargets cutsB c1985.i c1985.S
sym_walk w1993 := run code jumpTargets cutsB c1993.i c1993.S
sym_walk w1995 := run code jumpTargets cutsB c1995.i c1995.S
sym_walk w2007 := run code jumpTargets cutsB c2007.i c2007.S
sym_walk w2008 := run code jumpTargets cutsB c2008.i c2008.S
sym_walk w2016 := run code jumpTargets cutsB c2016.i c2016.S
sym_walk w2017 := run code jumpTargets cutsB c2017.i c2017.S
sym_walk w2023 := run code jumpTargets cutsB c2023.i c2023.S
sym_walk w2034 := run code jumpTargets cutsB c2034.i c2034.S
sym_walk w2057 := run code jumpTargets cutsB c2057.i c2057.S
sym_walk w2064 := run code jumpTargets cutsB c2064.i c2064.S
sym_walk w2069 := run code jumpTargets cutsB c2069.i c2069.S
sym_walk w2070 := run code jumpTargets cutsB c2070.i c2070.S
sym_walk w2075 := run code jumpTargets cutsB c2075.i c2075.S
sym_walk w2085 := run code jumpTargets cutsB c2085.i c2085.S
sym_walk w2087 := run code jumpTargets cutsB c2087.i c2087.S
sym_walk w2097 := run code jumpTargets cutsB c2097.i c2097.S
sym_walk w2102 := run code jumpTargets cutsB c2102.i c2102.S
sym_walk w2113 := run code jumpTargets cutsB c2113.i c2113.S
sym_walk w2118 := run code jumpTargets cutsB c2118.i c2118.S
sym_walk w2128 := run code jumpTargets cutsB c2128.i c2128.S
sym_walk w2151 := run code jumpTargets cutsB c2151.i c2151.S
sym_walk w2153 := run code jumpTargets cutsB c2153.i c2153.S
sym_walk w2168 := run code jumpTargets cutsB c2168.i c2168.S
sym_walk w2169 := run code jumpTargets cutsB c2169.i c2169.S
sym_walk w2185 := run code jumpTargets cutsB c2185.i c2185.S
sym_walk w2186 := run code jumpTargets cutsB c2186.i c2186.S
sym_walk w2204 := run code jumpTargets cutsB c2204.i c2204.S
sym_walk w2205 := run code jumpTargets cutsB c2205.i c2205.S
sym_walk w2211 := run code jumpTargets cutsB c2211.i c2211.S
sym_walk w2212 := run code jumpTargets cutsB c2212.i c2212.S
sym_walk w2217 := run code jumpTargets cutsB c2217.i c2217.S
sym_walk w2223 := run code jumpTargets cutsB c2223.i c2223.S
sym_walk w2224 := run code jumpTargets cutsB c2224.i c2224.S
sym_walk w2227 := run code jumpTargets cutsB c2227.i c2227.S
sym_walk w2242 := run code jumpTargets cutsB c2242.i c2242.S
sym_walk w2243 := run code jumpTargets cutsB c2243.i c2243.S
sym_walk w2249 := run code jumpTargets cutsB c2249.i c2249.S
sym_walk w2250 := run code jumpTargets cutsB c2250.i c2250.S
sym_walk w2254 := run code jumpTargets cutsB c2254.i c2254.S
sym_walk w2255 := run code jumpTargets cutsB c2255.i c2255.S
sym_walk w2280 := run code jumpTargets cutsB c2280.i c2280.S
sym_walk w3965 := run code jumpTargets cutsB c3965.i c3965.S
sym_walk w3966 := run code jumpTargets cutsB c3966.i c3966.S

theorem w1798_ok : (run code jumpTargets cutsB c1798.i c1798.S).all (walkB c1798
    [.edge c1803 7]) = true := by
  rw [w1798]; decide +kernel

theorem w1803_ok : (run code jumpTargets cutsB c1803.i c1803.S).all (walkB c1803
    [.edge c2280 7, .edge c3965 7, .edge c1817 7]) = true := by
  rw [w1803]; decide +kernel

theorem w1817_ok : (run code jumpTargets cutsB c1817.i c1817.S).all (walkB c1817
    [.edge c1827 7 (some [(31, .bin .mul .W64 (.var 31) (.lit 88)), (32, .load 7 0 8),
      (33, .bin .add .W64 (.var 1082) (.bin .mul .W64 (.var 31) (.lit 88))), (34, .load 7 8 8), (100, .var 1082)])
      (some [])]) = true := by
  rw [w1817]; decide +kernel

theorem w1823_ok : (run code jumpTargets cutsB c1823.i c1823.S).all (walkB c1823
    [.edge c3965 7 (some [(31, .lit 88)]) (some []),
     .edge c1827 7 (some [(31, .bin .add .W64 (.lit 18446744073709551528) (.var 31)), (34, .var 35), (100, .var 34)])
      (some [])]) = true := by
  rw [w1823]; decide +kernel

theorem w1827_ok : (run code jumpTargets cutsB c1827.i c1827.S).all (walkB c1827
    [.edge c1823 7 (some [(34, .ptr 7 88), (35, .var 34)]) (some []),
     .edge c1823 7 (some [(34, .ptr 7 88), (35, .var 34)]) (some []),
     .edge c1835 7 (some [(31, .var 32), (32, .lit 32), (34, .ptr 7 88), (35, .var 34), (36, .ptr 7 0)])
      (some [])]) = true := by
  rw [w1827]; decide +kernel

theorem w1835_ok : (run code jumpTargets cutsB c1835.i c1835.S).all (walkB c1835
    [.callTo
      { B := c1836, p := 7, res := [(.rax, 31)], σ := some [(32, .var 31)], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 32)] }]) = true := by
  rw [w1835]; decide +kernel

theorem w1836_ok : (run code jumpTargets cutsB c1836.i c1836.S).all (walkB c1836
    [.stop, .edge c1838 7 (some [(109, .var 31), (31, .var 32), (32, .var 33), (33, .var 34), (34, .var 35),
      (35, .var 36)]) (some [])]) = true := by
  rw [w1836]; decide +kernel

theorem w1838_ok : (run code jumpTargets cutsB c1838.i c1838.S).all (walkB c1838
    [.edge c1896 7 (some [(31, .lit 88), (32, .var 35), (1020, .ptr 7 0)]) (some [⟨0, 168, 8, .ptr 7 0⟩,
      ⟨0, 296, 8, .lit 1⟩, ⟨0, 288, 8, .ptr 7 0⟩, ⟨0, 280, 8, .lit 4⟩, ⟨7, 0, 8, .var 35⟩]),
     .edge c1846 7 (some [(31, .ptr 7 0), (32, .var 31), (33, .var 32), (34, .var 33), (35, .var 34), (1034, .lit 4),
      (1035, .ptr 7 0), (1076, .lit 1)]) (some [⟨0, 616, 8, .lit 1⟩, ⟨0, 296, 8, .lit 1⟩, ⟨0, 288, 8, .ptr 7 0⟩,
      ⟨0, 280, 8, .lit 4⟩, ⟨7, 0, 8, .var 35⟩])]) = true := by
  rw [w1838]; decide +kernel

theorem w1846_ok : (run code jumpTargets cutsB c1846.i c1846.S).all (walkB c1846
    [.edge c1853 7 (some [(34, .var 35), (100, .var 34)]) (some [])]) = true := by
  rw [w1846]; decide +kernel

theorem w1849_ok : (run code jumpTargets cutsB c1849.i c1849.S).all (walkB c1849
    [.edge c2254 7 (some [(31, .var 1076), (32, .var 1035), (1012, .var 1034), (1020, .var 1035)])
      (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩]),
     .edge c2249 7 (some [(31, .var 1076), (32, .var 1035), (1012, .var 1034), (1020, .var 1035)])
      (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩]),
     .edge c1884 7 (some [(1012, .var 1034), (1020, .var 1035)]) (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩]),
     .edge c1853 7 (some [(34, .var 35), (100, .var 34)]) (some [])]) = true := by
  rw [w1849]; decide +kernel

theorem w1853_ok : (run code jumpTargets cutsB c1853.i c1853.S).all (walkB c1853
    [.edge c1849 7 (some [(34, .ptr 7 88), (35, .var 34)]) (some []),
     .edge c1849 7 (some [(34, .ptr 7 88), (35, .var 34)]) (some []),
     .edge c1871 7 (some [(40, .var 31), (31, .var 32), (41, .var 1076), (32, .var 33), (33, .ptr 7 88),
      (35, .ptr 7 0), (110, .bin .add .W64 (.var 31) (.bin .mul .W64 (.var 1076) (.lit 8)))]) (some []),
     .edge c1867 7 (some [(31, .var 32), (32, .lit 8), (33, .lit 1), (34, .var 1076), (35, .ptr 0 280), (36, .lit 8),
      (37, .var 33), (38, .ptr 7 88), (39, .var 34), (40, .ptr 7 0)]) (some [])]) = true := by
  rw [w1853]; decide +kernel

theorem w1867_ok : (run code jumpTargets cutsB c1867.i c1867.S).all (walkB c1867
    [.callTo
      { B := c1868, p := 7, res := [], resM := [(0, 280, 1034), (0, 288, 1035)], clim := [(0, 280, 296)],
        σ := some [(32, .var 37), (33, .var 38), (34, .var 39), (35, .var 40)], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 35), (.rsi, .var 34), (.rdx, .var 33), (.rcx, .var 32), (.r8, .var 36)] }]) = true := by
  rw [w1867]; decide +kernel

theorem w1868_ok : (run code jumpTargets cutsB c1868.i c1868.S).all (walkB c1868
    [.edge c1871 7 (some [(40, .var 1035), (41, .var 1076),
      (110, .bin .add .W64 (.var 1035) (.bin .mul .W64 (.var 1076) (.lit 8)))]) (some [])]) = true := by
  rw [w1868]; decide +kernel

theorem w1871_ok : (run code jumpTargets cutsB c1871.i c1871.S).all (walkB c1871
    [.edge c1846 7 (some [(31, .var 40), (32, .var 31), (33, .var 32), (34, .var 33), (35, .var 34),
      (1076, .bin .add .W64 (.var 41) (.lit 1))]) (some [⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
      ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨7, 0, 8, .var 35⟩]),
     .edge c2254 7 (some [(31, .bin .add .W64 (.var 41) (.lit 1)), (32, .var 1035), (1012, .var 1034),
      (1020, .var 1035), (1076, .bin .add .W64 (.var 41) (.lit 1))]) (some [⟨0, 168, 8, .var 1035⟩,
      ⟨0, 104, 8, .var 1034⟩, ⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
      ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨7, 0, 8, .var 35⟩]),
     .edge c2249 7 (some [(31, .bin .add .W64 (.var 41) (.lit 1)), (32, .var 1035), (1012, .var 1034),
      (1020, .var 1035), (1076, .bin .add .W64 (.var 41) (.lit 1))]) (some [⟨0, 168, 8, .var 1035⟩,
      ⟨0, 104, 8, .var 1034⟩, ⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
      ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨7, 0, 8, .var 35⟩]),
     .edge c1884 7 (some [(1012, .var 1034), (1020, .var 1035), (1076, .bin .add .W64 (.var 41) (.lit 1))])
      (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩, ⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
      ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨7, 0, 8, .var 35⟩])]) = true := by
  rw [w1871]; decide +kernel

theorem w1884_ok : (run code jumpTargets cutsB c1884.i c1884.S).all (walkB c1884
    [.edge c1886 7]) = true := by
  rw [w1884]; decide +kernel

theorem w1886_ok : (run code jumpTargets cutsB c1886.i c1886.S).all (walkB c1886
    [.callTo { B := c1887, p := 7, res := [(.rax, 31)] }]) = true := by
  rw [w1886]; decide +kernel

theorem w1887_ok : (run code jumpTargets cutsB c1887.i c1887.S).all (walkB c1887
    [.stop, .edge c1891 7]) = true := by
  rw [w1887]; decide +kernel

theorem w1891_ok : (run code jumpTargets cutsB c1891.i c1891.S).all (walkB c1891
    [.edge c1904 7]) = true := by
  rw [w1891]; decide +kernel

theorem w1896_ok : (run code jumpTargets cutsB c1896.i c1896.S).all (walkB c1896
    [.callTo { B := c1897, p := 7, res := [(.rax, 31)] }]) = true := by
  rw [w1896]; decide +kernel

theorem w1897_ok : (run code jumpTargets cutsB c1897.i c1897.S).all (walkB c1897
    [.stop, .edge c1904 7]) = true := by
  rw [w1897]; decide +kernel

theorem w1904_ok : (run code jumpTargets cutsB c1904.i c1904.S).all (walkB c1904
    [.edge c1936 9, .edge c1923 9]) = true := by
  rw [w1904]; decide +kernel

theorem w1923_ok : (run code jumpTargets cutsB c1923.i c1923.S).all (walkB c1923
    [.callTo { B := c1924, p := 9, res := [(.rax, 31)] }]) = true := by
  rw [w1923]; decide +kernel

theorem w1924_ok : (run code jumpTargets cutsB c1924.i c1924.S).all (walkB c1924
    [.stop, .edge c1930 9]) = true := by
  rw [w1924]; decide +kernel

theorem w1930_ok : (run code jumpTargets cutsB c1930.i c1930.S).all (walkB c1930
    [.callTo { B := c1931, p := 9, res := [] }]) = true := by
  rw [w1930]; decide +kernel

theorem w1931_ok : (run code jumpTargets cutsB c1931.i c1931.S).all (walkB c1931
    [.edge c1936 9]) = true := by
  rw [w1931]; decide +kernel

theorem w1936_ok : (run code jumpTargets cutsB c1936.i c1936.S).all (walkB c1936
    [.edge c1993 7, .edge c1958 7]) = true := by
  rw [w1936]; decide +kernel

theorem w1958_ok : (run code jumpTargets cutsB c1958.i c1958.S).all (walkB c1958
    [.edge c1798 7, .edge c1969 7]) = true := by
  rw [w1958]; decide +kernel

theorem w1969_ok : (run code jumpTargets cutsB c1969.i c1969.S).all (walkB c1969
    [.callTo { B := c1970, p := 7, res := [] }]) = true := by
  rw [w1969]; decide +kernel

theorem w1970_ok : (run code jumpTargets cutsB c1970.i c1970.S).all (walkB c1970
    [.edge c1798 7]) = true := by
  rw [w1970]; decide +kernel

theorem w1971_ok : (run code jumpTargets cutsB c1971.i c1971.S).all (walkB c1971
    [.edge c1974 7]) = true := by
  rw [w1971]; decide +kernel

theorem w1974_ok : (run code jumpTargets cutsB c1974.i c1974.S).all (walkB c1974
    [.edge c1985 7]) = true := by
  rw [w1974]; decide +kernel

theorem w1985_ok : (run code jumpTargets cutsB c1985.i c1985.S).all (walkB c1985
    [.edge c1958 7, .edge c1993 7]) = true := by
  rw [w1985]; decide +kernel

theorem w1993_ok : (run code jumpTargets cutsB c1993.i c1993.S).all (walkB c1993
    [.edge c1995 7]) = true := by
  rw [w1993]; decide +kernel

theorem w1995_ok : (run code jumpTargets cutsB c1995.i c1995.S).all (walkB c1995
    [.edge c2023 8, .edge c2007 7]) = true := by
  rw [w1995]; decide +kernel

theorem w2007_ok : (run code jumpTargets cutsB c2007.i c2007.S).all (walkB c2007
    [.callTo { B := c2008, p := 7, res := [(.rax, 31)] }]) = true := by
  rw [w2007]; decide +kernel

theorem w2008_ok : (run code jumpTargets cutsB c2008.i c2008.S).all (walkB c2008
    [.stop, .edge c2016 7]) = true := by
  rw [w2008]; decide +kernel

theorem w2016_ok : (run code jumpTargets cutsB c2016.i c2016.S).all (walkB c2016
    [.callTo { B := c2017, p := 7, res := [] }]) = true := by
  rw [w2016]; decide +kernel

theorem w2017_ok : (run code jumpTargets cutsB c2017.i c2017.S).all (walkB c2017
    [.edge c2023 7]) = true := by
  rw [w2017]; decide +kernel

theorem w2023_ok : (run code jumpTargets cutsB c2023.i c2023.S).all (walkB c2023
    [.edge c2168 7, .edge c2034 7]) = true := by
  rw [w2023]; decide +kernel

theorem w2034_ok : (run code jumpTargets cutsB c2034.i c2034.S).all (walkB c2034
    [.edge c2064 7, .edge c2102 7, .edge c2118 7,
    .edge c2064 7, .edge c2057 7]) = true := by
  rw [w2034]; decide +kernel

theorem w2057_ok : (run code jumpTargets cutsB c2057.i c2057.S).all (walkB c2057
    [.edge c2128 7, .edge c2057 7, .edge c2064 7]) = true := by
  rw [w2057]; decide +kernel

theorem w2064_ok : (run code jumpTargets cutsB c2064.i c2064.S).all (walkB c2064
    [.edge c2075 7, .edge c2069 7]) = true := by
  rw [w2064]; decide +kernel

theorem w2069_ok : (run code jumpTargets cutsB c2069.i c2069.S).all (walkB c2069
    [.callTo { B := c2070, p := 7, res := [] }]) = true := by
  rw [w2069]; decide +kernel

theorem w2070_ok : (run code jumpTargets cutsB c2070.i c2070.S).all (walkB c2070
    [.edge c2075 7]) = true := by
  rw [w2070]; decide +kernel

theorem w2075_ok : (run code jumpTargets cutsB c2075.i c2075.S).all (walkB c2075
    [.edge c2085 7]) = true := by
  rw [w2075]; decide +kernel

theorem w2085_ok : (run code jumpTargets cutsB c2085.i c2085.S).all (walkB c2085
    [.edge c2087 7]) = true := by
  rw [w2085]; decide +kernel

theorem w2087_ok : (run code jumpTargets cutsB c2087.i c2087.S).all (walkB c2087
    [.edge c2034 7, .edge c2168 7]) = true := by
  rw [w2087]; decide +kernel

theorem w2097_ok : (run code jumpTargets cutsB c2097.i c2097.S).all (walkB c2097
    [.edge c2064 7, .edge c2102 7]) = true := by
  rw [w2097]; decide +kernel

theorem w2102_ok : (run code jumpTargets cutsB c2102.i c2102.S).all (walkB c2102
    [.edge c2097 7, .edge c2097 7, .edge c2128 7]) = true := by
  rw [w2102]; decide +kernel

theorem w2113_ok : (run code jumpTargets cutsB c2113.i c2113.S).all (walkB c2113
    [.edge c2064 7, .edge c2118 7]) = true := by
  rw [w2113]; decide +kernel

theorem w2118_ok : (run code jumpTargets cutsB c2118.i c2118.S).all (walkB c2118
    [.edge c2113 7, .edge c2113 7, .edge c2113 7,
    .edge c2128 7]) = true := by
  rw [w2118]; decide +kernel

theorem w2128_ok : (run code jumpTargets cutsB c2128.i c2128.S).all (walkB c2128
    [.edge c2087 7, .edge c2087 7, .edge c2087 7,
    .edge c2151 7]) = true := by
  rw [w2128]; decide +kernel

theorem w2151_ok : (run code jumpTargets cutsB c2151.i c2151.S).all (walkB c2151
    [.edge c2153 7]) = true := by
  rw [w2151]; decide +kernel

theorem w2153_ok : (run code jumpTargets cutsB c2153.i c2153.S).all (walkB c2153
    [.edge c2085 7]) = true := by
  rw [w2153]; decide +kernel

theorem w2168_ok : (run code jumpTargets cutsB c2168.i c2168.S).all (walkB c2168
    [.edge c2169 7]) = true := by
  rw [w2168]; decide +kernel

theorem w2169_ok : (run code jumpTargets cutsB c2169.i c2169.S).all (walkB c2169
    [.edge c2217 8, .edge c2204 7, .edge c1971 7,
    .edge c2185 7]) = true := by
  rw [w2169]; decide +kernel

theorem w2185_ok : (run code jumpTargets cutsB c2185.i c2185.S).all (walkB c2185
    [.callTo { B := c2186, p := 7, res := [] }]) = true := by
  rw [w2185]; decide +kernel

theorem w2186_ok : (run code jumpTargets cutsB c2186.i c2186.S).all (walkB c2186
    [.edge c1971 7]) = true := by
  rw [w2186]; decide +kernel

theorem w2204_ok : (run code jumpTargets cutsB c2204.i c2204.S).all (walkB c2204
    [.callTo { B := c2205, p := 7, res := [(.rax, 31)] }]) = true := by
  rw [w2204]; decide +kernel

theorem w2205_ok : (run code jumpTargets cutsB c2205.i c2205.S).all (walkB c2205
    [.stop, .edge c2211 7]) = true := by
  rw [w2205]; decide +kernel

theorem w2211_ok : (run code jumpTargets cutsB c2211.i c2211.S).all (walkB c2211
    [.callTo { B := c2212, p := 7, res := [] }]) = true := by
  rw [w2211]; decide +kernel

theorem w2212_ok : (run code jumpTargets cutsB c2212.i c2212.S).all (walkB c2212
    [.edge c2217 7]) = true := by
  rw [w2212]; decide +kernel

theorem w2217_ok : (run code jumpTargets cutsB c2217.i c2217.S).all (walkB c2217
    [.edge c2224 7, .edge c2223 7]) = true := by
  rw [w2217]; decide +kernel

theorem w2223_ok : (run code jumpTargets cutsB c2223.i c2223.S).all (walkB c2223
    [.callTo { B := c2224, p := 7, res := [] }]) = true := by
  rw [w2223]; decide +kernel

theorem w2224_ok : (run code jumpTargets cutsB c2224.i c2224.S).all (walkB c2224
    [.edge c2227 7]) = true := by
  rw [w2224]; decide +kernel

theorem w2227_ok : (run code jumpTargets cutsB c2227.i c2227.S).all (walkB c2227
    [.edge c1985 7, .edge c2242 7]) = true := by
  rw [w2227]; decide +kernel

theorem w2242_ok : (run code jumpTargets cutsB c2242.i c2242.S).all (walkB c2242
    [.callTo { B := c2243, p := 7, res := [] }]) = true := by
  rw [w2242]; decide +kernel

theorem w2243_ok : (run code jumpTargets cutsB c2243.i c2243.S).all (walkB c2243
    [.edge c1985 7]) = true := by
  rw [w2243]; decide +kernel

theorem w2249_ok : (run code jumpTargets cutsB c2249.i c2249.S).all (walkB c2249
    [.callTo
      { B := c2250, p := 7, res := [], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 32), (.rsi, .var 31)] }]) = true := by
  rw [w2249]; decide +kernel

theorem w2250_ok : (run code jumpTargets cutsB c2250.i c2250.S).all (walkB c2250
    [.edge c1884 7 (some []) (some [])]) = true := by
  rw [w2250]; decide +kernel

theorem w2254_ok : (run code jumpTargets cutsB c2254.i c2254.S).all (walkB c2254
    [.callTo
      { B := c2255, p := 7, res := [], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 32), (.rsi, .var 31)] }]) = true := by
  rw [w2254]; decide +kernel

theorem w2255_ok : (run code jumpTargets cutsB c2255.i c2255.S).all (walkB c2255
    [.edge c1884 7 (some []) (some [])]) = true := by
  rw [w2255]; decide +kernel

theorem w2280_ok : (run code jumpTargets cutsB c2280.i c2280.S).all (walkB c2280
    [.callTo { B := c2281, p := 7, res := [] }]) = true := by
  rw [w2280]; decide +kernel

theorem w3965_ok : (run code jumpTargets cutsB c3965.i c3965.S).all (walkB c3965
    [.callTo
      { B := c3966, p := 7, res := [(.rax, 31)], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 31)] }]) = true := by
  rw [w3965]; decide +kernel

theorem w3966_ok : (run code jumpTargets cutsB c3966.i c3966.S).all (walkB c3966
    [.stop, .stop]) = true := by
  rw [w3966]; decide +kernel

end

end ProverAsm.Bus.X64.Balance
