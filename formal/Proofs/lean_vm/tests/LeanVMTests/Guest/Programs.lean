/-
  LeanVMTests.Guest.Programs

  Test programs as syntax trees, with their public inputs and witness streams.
-/

import LeanVM.Guest.Source

namespace LeanVMTests.Guest.Programs

open LeanVM.Guest.Source

/-- A test program: its AST, the public input it publishes and its witness streams, each word as its limbs. -/
structure TestProgram where
  name : String
  program : Program
  publicInput : List (Nat × Nat × Nat)
  streams : List (String × List (List (Nat × Nat × Nat)))

/-- The program `conditionals`. -/
def prog_conditionals : TestProgram where
  name := "conditionals"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 11 (.let_ "r" (.heapBuf 4)),
        .mk 12 (.let_ "x" (.gpow 3)),
        .mk 13 (.ite true (.var "x") (.gpow 3) [
          .mk 14 (.store (.var "r") (.lit 1) (.lit 5))] [
          .mk 16 (.store (.var "r") (.lit 1) (.lit 7))] false),
        .mk 17 (.ite true (.var "x") .gen [
          .mk 18 (.store (.var "r") .gen (.lit 11))] [
          .mk 19 (.ite true (.var "x") (.gpow 3) [
            .mk 20 (.store (.var "r") .gen (.lit 13))] [
            .mk 22 (.store (.var "r") .gen (.lit 15))] false)] false),
        .mk 23 (.for_ "i" 0 (.const 4) [
          .mk 24 (.ite true (.var "i") (.gpow 2) [
            .mk 25 (.store (.var "r") (.gpow 2) (.lit 17))] [] false)]),
        .mk 26 (.let_ "p" (.gpow 0)),
        .mk 27 (.store (.var "p") (.lit 1) (.index (.var "r") (.lit 1))),
        .mk 28 (.store (.var "p") .gen (.add (.index (.var "r") .gen) (.index (.var "r") (.gpow 2)))),
        .mk 29 (.ret [])] }],
    []⟩
  publicInput := [(5, 0, 0), (28, 0, 0)]
  streams := []

/-- The program `const_params`. -/
def prog_const_params : TestProgram where
  name := "const_params"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 13 (.let_ "buf" (.heapBuf 4)),
        .mk 14 (.store (.var "buf") (.lit 1) (.lit 5)),
        .mk 15 (.store (.var "buf") .gen (.lit 7)),
        .mk 16 (.store (.var "buf") (.gpow 2) (.lit 11)),
        .mk 17 (.store (.var "buf") (.gpow 3) (.lit 13)),
        .mk 18 (.letTuple ["a0", "a1"] "hash_pair" [(.var "buf"), (.lit 0)]),
        .mk 19 (.let_ "x" .gen),
        .mk 20 (.match_ [(.var "b0"), (.var "b1")] (.var "x") [
          (.call "hash_pair" [(.var "buf"), (.lit 0)]),
          (.call "hash_pair" [(.var "buf"), (.lit 1)])]),
        .mk 21 (.let_ "p" (.gpow 0)),
        .mk 22 (.store (.var "p") (.lit 1) (.add (.var "a0") (.var "b0"))),
        .mk 23 (.store (.var "p") .gen (.add (.var "a1") (.var "b1"))),
        .mk 24 (.ret [])] }, 
    { name := "hash_pair", params := [⟨"buf", (.runtime .scalar)⟩, ⟨"k", .const⟩], returnShapes := [.scalar, .scalar],
      inline := false,
      body := [
        .mk 28 (.let_ "h" (.stackBuf 2)),
        .mk 29 (.call "keccak" [(.slice (.var "buf") (.mul (.var "k") (.lit 2)) (.add (.mul (.var "k") (.lit 2)) (.lit 2))), (.slice (.var "buf") (.mul (.var "k") (.lit 2)) (.add (.mul (.var "k") (.lit 2)) (.lit 2))), (.var "h")]),
        .mk 30 (.ret [(.index (.var "h") (.lit 0)), (.index (.var "h") (.lit 1))])] }],
    []⟩
  publicInput := [(8419436658373306735, 8560260442381905814, 0), (16553279757884611295, 2202256311726981445, 0)]
  streams := []

/-- The program `fibonacci`. -/
def prog_fibonacci : TestProgram where
  name := "fibonacci"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 9 (.let_ "fib" (.heapBuf 12)),
        .mk 10 (.store (.var "fib") (.lit 1) (.gpow 0)),
        .mk 11 (.store (.var "fib") .gen .gen),
        .mk 12 (.for_ "i" 0 (.const 10) [
          .mk 13 (.store (.var "fib") (.mul (.mul (.var "i") .gen) .gen) (.mul (.index (.var "fib") (.var "i")) (.index (.var "fib") (.mul (.var "i") .gen))))]),
        .mk 14 (.let_ "out" (.index (.var "fib") (.gpow 11))),
        .mk 15 (.assertEq (.var "out") (.gpow 89)),
        .mk 16 (.assertLt (.var "out") (.const 128)),
        .mk 17 (.let_ "p" (.gpow 0)),
        .mk 18 (.store (.var "p") (.lit 1) (.var "out")),
        .mk 19 (.store (.var "p") .gen (.var "out")),
        .mk 20 (.ret [])] }],
    []⟩
  publicInput := [(905969664, 0, 0), (905969664, 0, 0)]
  streams := []

/-- The program `hash_heap_chain`. -/
def prog_hash_heap_chain : TestProgram where
  name := "hash_heap_chain"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 12 (.let_ "buf" (.heapBuf 8)),
        .mk 13 (.store (.var "buf") (.lit 1) (.lit 5)),
        .mk 14 (.store (.var "buf") .gen (.lit 7)),
        .mk 15 (.for_ "i" 0 (.const 3) [
          .mk 16 (.let_ "b" (.mul (.var "i") (.var "i"))),
          .mk 17 (.call "keccak" [(.slice (.var "buf") (.var "b") (.add (.var "b") (.lit 2))), (.slice (.var "buf") (.var "b") (.add (.var "b") (.lit 2))), (.slice (.var "buf") (.mul (.var "b") (.gpow 2)) (.add (.mul (.var "b") (.gpow 2)) (.lit 2)))])]),
        .mk 18 (.let_ "p" (.gpow 0)),
        .mk 19 (.store (.var "p") (.lit 1) (.index (.var "buf") (.gpow 6))),
        .mk 20 (.store (.var "p") .gen (.index (.var "buf") (.gpow 7))),
        .mk 21 (.ret [])] }],
    []⟩
  publicInput := [(9965072543559310962, 1476713437931028367, 0), (15038022416799512296, 6478900027803842741, 0)]
  streams := []

/-- The program `hash_slices`. -/
def prog_hash_slices : TestProgram where
  name := "hash_slices"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 12 (.let_ "a" (.stackBuf 4)),
        .mk 13 (.store (.var "a") (.lit 0) (.lit 5)),
        .mk 14 (.store (.var "a") (.lit 1) (.lit 7)),
        .mk 15 (.store (.var "a") (.lit 2) (.lit 0)),
        .mk 16 (.store (.var "a") (.lit 3) (.lit 0)),
        .mk 17 (.let_ "hb" (.heapBuf 4)),
        .mk 18 (.store (.var "hb") (.lit 1) (.lit 11)),
        .mk 19 (.store (.var "hb") .gen (.lit 13)),
        .mk 20 (.let_ "x" (.lit 0)),
        .mk 21 (.let_ "h" (.stackBuf 2)),
        .mk 22 (.call "keccak" [(.slice (.var "a") (.var "x") (.add (.var "x") (.lit 2))), (.slice (.var "hb") (.lit 0) (.lit 2)), (.var "h")]),
        .mk 23 (.call "keccak" [(.var "h"), (.slice (.var "a") (.lit 0) (.lit 2)), (.slice (.var "hb") (.lit 2) (.lit 4))]),
        .mk 24 (.let_ "p" (.gpow 0)),
        .mk 25 (.store (.var "p") (.lit 1) (.index (.var "hb") (.gpow 2))),
        .mk 26 (.store (.var "p") .gen (.index (.var "hb") (.gpow 3))),
        .mk 27 (.ret [])] }],
    []⟩
  publicInput := [(13374056479446869119, 1165808885054174911, 0), (10395465580989337593, 17035173510591191626, 0)]
  streams := []

/-- The program `heapbuf_dyn`. -/
def prog_heapbuf_dyn : TestProgram where
  name := "heapbuf_dyn"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 13 (.let_ "mb" (.stackBuf 1)),
        .mk 14 (.hintWitness (.slice (.var "mb") (.lit 0) (.lit 1)) "m"),
        .mk 15 (.let_ "m" (.index (.var "mb") (.lit 0))),
        .mk 16 (.let_ "buf" (.heapBufDyn (.mul (.var "m") (.var "m")))),
        .mk 17 (.hintWitness (.slice (.var "buf") (.lit 0) (.lit 4)) "vals"),
        .mk 18 (.let_ "s" (.add (.add (.add (.index (.var "buf") (.lit 1)) (.index (.var "buf") .gen)) (.index (.var "buf") (.gpow 2))) (.index (.var "buf") (.gpow 3)))),
        .mk 19 (.let_ "p" (.gpow 0)),
        .mk 20 (.store (.var "p") (.lit 1) (.var "s")),
        .mk 21 (.store (.var "p") .gen (.gpow 3)),
        .mk 22 (.ret [])] }],
    []⟩
  publicInput := [(15, 0, 0), (8, 0, 0)]
  streams := [("m", [[(4, 0, 0)]]), ("vals", [[(1, 0, 0), (2, 0, 0), (4, 0, 0), (8, 0, 0)]])]

/-- The program `hint`. -/
def prog_hint : TestProgram where
  name := "hint"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 16 (.let_ "sb" (.stackBuf 2)),
        .mk 17 (.hintWitness (.var "sb") "r"),
        .mk 18 (.assertLt (.index (.var "sb") (.lit 0)) (.const 8)),
        .mk 19 (.assertEq (.index (.var "sb") (.lit 1)) (.lit 12)),
        .mk 20 (.let_ "hb" (.heapBuf 4)),
        .mk 21 (.hintWitness (.slice (.var "hb") (.lit 0) (.lit 3)) "h"),
        .mk 22 (.assertEq (.add (.index (.var "hb") (.lit 1)) (.index (.var "hb") .gen)) (.index (.var "hb") (.gpow 2))),
        .mk 23 (.hintWitness (.slice (.var "hb") (.lit 3) (.lit 4)) "r"),
        .mk 24 (.assertEq (.index (.var "hb") (.gpow 3)) (.lit 9)),
        .mk 25 (.let_ "p" (.gpow 0)),
        .mk 26 (.store (.var "p") (.lit 1) (.index (.var "sb") (.lit 0))),
        .mk 27 (.store (.var "p") .gen (.index (.var "hb") (.gpow 2))),
        .mk 28 (.ret [])] }],
    []⟩
  publicInput := [(32, 0, 0), (6, 0, 0)]
  streams := [("h", [[(3, 0, 0), (5, 0, 0), (6, 0, 0)]]), ("r", [[(32, 0, 0), (12, 0, 0)], [(9, 0, 0)]])]

/-- The program `identities`. -/
def prog_identities : TestProgram where
  name := "identities"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 8 (.let_ "x" (.mul .gen .gen)),
        .mk 9 (.assertEq (.var "x") (.gpow 2)),
        .mk 10 (.assertLt (.var "x") (.const 3)),
        .mk 11 (.let_ "y" (.add (.var "x") (.var "x"))),
        .mk 12 (.assertEq (.var "y") (.lit 0)),
        .mk 13 (.ret [])] }],
    []⟩
  publicInput := [(0, 0, 0), (0, 0, 0)]
  streams := []

/-- The program `inline`. -/
def prog_inline : TestProgram where
  name := "inline"
  program := ⟨[
    { name := "advance", params := [⟨"cur", (.runtime .scalar)⟩, ⟨"k", (.runtime .scalar)⟩], returnShapes := [.scalar],
      inline := true,
      body := [
        .mk 13 (.ret [(.mul (.mul (.var "cur") .gen) (.var "k"))])] }, 
    { name := "word", params := [⟨"a", (.runtime .scalar)⟩, ⟨"b", (.runtime .scalar)⟩, ⟨"j", .const⟩], returnShapes := [.scalar],
      inline := true,
      body := [
        .mk 18 (.let_ "w" (.var "a")),
        .mk 19 (.ite true (.var "j") (.lit 2) [
          .mk 20 (.let_ "w" (.var "b"))] [] true),
        .mk 21 (.ret [(.var "w")])] }, 
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 25 (.letHintWitness "x" "x"),
        .mk 26 (.assertLt (.var "x") (.const 3)),
        .mk 27 (.let_ "y" (.call "advance" [(.var "x"), (.lit 1)])),
        .mk 28 (.let_ "s" (.stackBuf 1)),
        .mk 29 (.store (.var "s") (.lit 0) (.call "word" [(.var "y"), (.lit 5), (.lit 0)])),
        .mk 30 (.match_ [(.var "r")] (.var "x") [
          (.call "word" [(.index (.var "s") (.lit 0)), (.lit 10), (.lit 0)]),
          (.call "word" [(.index (.var "s") (.lit 0)), (.lit 10), (.lit 1)]),
          (.call "word" [(.index (.var "s") (.lit 0)), (.lit 10), (.lit 2)])]),
        .mk 31 (.let_ "p" (.gpow 0)),
        .mk 32 (.store (.var "p") (.lit 1) (.index (.var "s") (.lit 0))),
        .mk 33 (.store (.var "p") .gen (.var "r")),
        .mk 34 (.ret [])] }],
    []⟩
  publicInput := [(8, 0, 0), (10, 0, 0)]
  streams := [("x", [[(4, 0, 0)]])]

/-- The program `loop_scopes`. -/
def prog_loop_scopes : TestProgram where
  name := "loop_scopes"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 18 (.let_ "out" (.heapBuf 8)),
        .mk 19 (.let_ "acc" (.lit 5)),
        .mk 20 (.let_ "w" (.gpow 3)),
        .mk 21 (.let_ "k" (.lit 7)),
        .mk 22 (.for_ "i" 0 (.const 2) [
          .mk 23 (.unroll "j" (.lit 0) (.lit 2) [
            .mk 24 (.ite true (.var "j") (.lit 0) [
              .mk 25 (.let_ "acc" (.var "i"))] [
              .mk 27 (.let_ "acc" (.mul (.var "acc") .gen))] false)]),
          .mk 28 (.ite true (.lit 1) (.lit 2) [
            .mk 29 (.let_ "w" .gen)] [] true),
          .mk 30 (.unroll "j" (.lit 0) (.lit 0) [
            .mk 31 (.let_ "w" .gen)]),
          .mk 32 (.unroll "k" (.lit 0) (.lit 1) [
            .mk 33 (.store (.var "out") (.mul (.var "i") (.gpow 4)) (.var "k"))]),
          .mk 34 (.store (.var "out") (.var "i") (.add (.mul (.var "acc") (.var "w")) (.var "k")))]),
        .mk 35 (.store (.var "out") (.pow (.gpow 2) (.lit 3)) (.lit 9)),
        .mk 36 (.let_ "p" (.gpow 0)),
        .mk 37 (.store (.var "p") (.lit 1) (.index (.var "out") (.lit 1))),
        .mk 38 (.store (.var "p") .gen (.add (.index (.var "out") .gen) (.index (.var "out") (.gpow 6)))),
        .mk 39 (.ret [])] }],
    []⟩
  publicInput := [(23, 0, 0), (46, 0, 0)]
  streams := []

/-- The program `match`. -/
def prog_match : TestProgram where
  name := "match"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 14 (.let_ "r" (.heapBuf 4)),
        .mk 15 (.let_ "x" (.gpow 2)),
        .mk 16 (.match_ [(.var "v")] (.var "x") [
          (.index (.var "FIRST") (.lit 0)),
          (.index (.var "FIRST") (.lit 1)),
          (.index (.var "FIRST") (.lit 2)),
          (.index (.var "FIRST") (.lit 3)),
          (.index (.var "FIRST") (.lit 4)),
          (.index (.var "FIRST") (.lit 5))]),
        .mk 17 (.store (.var "r") (.lit 1) (.var "v")),
        .mk 18 (.for_ "i" 0 (.const 3) [
          .mk 19 (.match_ [(.var "w")] (.var "i") [
            (.index (.var "SECOND") (.lit 0)),
            (.index (.var "SECOND") (.lit 1)),
            (.index (.var "SECOND") (.lit 2))]),
          .mk 20 (.store (.var "r") (.mul (.var "i") .gen) (.var "w"))]),
        .mk 21 (.let_ "p" (.gpow 0)),
        .mk 22 (.store (.var "p") (.lit 1) (.index (.var "r") (.lit 1))),
        .mk 23 (.store (.var "p") .gen (.add (.add (.index (.var "r") .gen) (.index (.var "r") (.gpow 2))) (.index (.var "r") (.gpow 3)))),
        .mk 24 (.ret [])] }],
    [("FIRST", [(11, 0, 0), (17, 0, 0), (21, 0, 0), (27, 0, 0), (31, 0, 0), (37, 0, 0)]), ("SECOND", [(5, 0, 0), (7, 0, 0), (9, 0, 0)])]⟩
  publicInput := [(21, 0, 0), (11, 0, 0)]
  streams := []

/-- The program `match_arms`. -/
def prog_match_arms : TestProgram where
  name := "match_arms"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 12 (.let_ "x" (.gpow 3)),
        .mk 13 (.match_ [(.var "r")] (.var "x") [
          (.call "shift" [(.lit 0)]),
          (.call "shift" [(.lit 1)]),
          (.call "shift" [(.lit 2)]),
          (.call "shift" [(.lit 3)]),
          (.call "shift" [(.lit 4)]),
          (.call "shift" [(.lit 5)])]),
        .mk 14 (.assertEq (.var "r") (.lit 6)),
        .mk 15 (.match_ [(.var "a"), (.var "b")] (.var "x") [
          (.call "two" [(.lit 1)]),
          (.call "two" [(.lit 1)]),
          (.call "two" [(.lit 2)]),
          (.call "two" [(.lit 3)]),
          (.call "two" [(.lit 4)]),
          (.call "two" [(.lit 5)])]),
        .mk 16 (.let_ "p" (.gpow 0)),
        .mk 17 (.store (.var "p") (.lit 1) (.var "r")),
        .mk 18 (.store (.var "p") .gen (.add (.var "a") (.var "b"))),
        .mk 19 (.ret [])] }, 
    { name := "shift", params := [⟨"v", (.runtime .scalar)⟩], returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 23 (.ret [(.mul (.var "v") .gen)])] }, 
    { name := "two", params := [⟨"v", (.runtime .scalar)⟩], returnShapes := [.scalar, .scalar],
      inline := false,
      body := [
        .mk 27 (.ret [(.var "v"), (.mul (.var "v") .gen)])] }],
    []⟩
  publicInput := [(6, 0, 0), (5, 0, 0)]
  streams := []

/-- The program `match_builtin`. -/
def prog_match_builtin : TestProgram where
  name := "match_builtin"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 10 (.match_ [(.var "r")] .gen [
          (.call "const" [(.lit 36893488147419103233)]),
          (.call "const" [(.lit 36893488147419103233)])]),
        .mk 11 (.let_ "p" (.gpow 0)),
        .mk 12 (.store (.var "p") (.lit 1) (.var "r")),
        .mk 13 (.store (.var "p") .gen (.var "r")),
        .mk 14 (.ret [])] }],
    []⟩
  publicInput := [(1, 2, 0), (1, 2, 0)]
  streams := []

/-- The program `nested`. -/
def prog_nested : TestProgram where
  name := "nested"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 16 (.let_ "acc" (.heapBuf 6)),
        .mk 17 (.for_ "i" 0 (.const 3) [
          .mk 18 (.assertLt (.var "i") (.const 3)),
          .mk 19 (.match_ [(.var "v")] (.var "i") [
            (.call "geom" [(.lit 1)]),
            (.index (.var "TAIL") (.lit 1)),
            (.index (.var "TAIL") (.lit 2))]),
          .mk 23 (.ite true (.var "i") (.mul (.var "i") (.gpow 0)) [
            .mk 24 (.store (.var "acc") (.var "i") (.var "v"))] [
            .mk 26 (.store (.var "acc") (.var "i") (.lit 0))] false)]),
        .mk 27 (.let_ "p" (.gpow 0)),
        .mk 28 (.store (.var "p") (.lit 1) (.add (.index (.var "acc") (.lit 1)) (.index (.var "acc") .gen))),
        .mk 29 (.store (.var "p") .gen (.index (.var "acc") (.gpow 2))),
        .mk 30 (.ret [])] }, 
    { name := "geom", params := [⟨"x", (.runtime .scalar)⟩], returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 34 (.ite true (.var "x") (.gpow 4) [
          .mk 35 (.ret [(.var "x")])] [] false),
        .mk 36 (.let_ "y" (.call "geom" [(.mul (.var "x") .gen)])),
        .mk 37 (.ret [(.add (.var "x") (.var "y"))])] }],
    [("TAIL", [(0, 0, 0), (5, 0, 0), (9, 0, 0)])]⟩
  publicInput := [(26, 0, 0), (9, 0, 0)]
  streams := []

/-- The program `range_wide`. -/
def prog_range_wide : TestProgram where
  name := "range_wide"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 11 (.letHintWitness "x" "x"),
        .mk 12 (.assertLt (.var "x") (.const 65537)),
        .mk 13 (.let_ "p" (.gpow 0)),
        .mk 14 (.store (.var "p") (.lit 1) (.var "x")),
        .mk 15 (.store (.var "p") .gen (.var "x")),
        .mk 16 (.ret [])] }],
    []⟩
  publicInput := [(72058698282434910, 0, 0), (72058698282434910, 0, 0)]
  streams := [("x", [[(72058698282434910, 0, 0)]])]

/-- The program `runtime_loop`. -/
def prog_runtime_loop : TestProgram where
  name := "runtime_loop"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 15 (.let_ "nb" (.stackBuf 1)),
        .mk 16 (.hintWitness (.slice (.var "nb") (.lit 0) (.lit 1)) "n"),
        .mk 17 (.let_ "n" (.index (.var "nb") (.lit 0))),
        .mk 18 (.assertLt (.var "n") (.const 16)),
        .mk 19 (.let_ "buf" (.heapBuf 40)),
        .mk 20 (.store (.var "buf") (.lit 1) .gen),
        .mk 21 (.for_ "i" 0 (.runtime (.var "n")) [
          .mk 22 (.store (.var "buf") (.mul (.var "i") .gen) (.mul (.index (.var "buf") (.var "i")) (.index (.var "buf") (.var "i"))))]),
        .mk 23 (.let_ "mb" (.stackBuf 1)),
        .mk 24 (.hintWitness (.slice (.var "mb") (.lit 0) (.lit 1)) "m"),
        .mk 25 (.let_ "m" (.index (.var "mb") (.lit 0))),
        .mk 26 (.assertLt (.var "m") (.const 16)),
        .mk 27 (.for_ "j" 0 (.runtime (.var "m")) [
          .mk 28 (.assertEq (.lit 1) (.lit 0))]),
        .mk 29 (.let_ "p" (.gpow 0)),
        .mk 30 (.store (.var "p") (.lit 1) (.index (.var "buf") (.var "n"))),
        .mk 31 (.store (.var "p") .gen (.var "n")),
        .mk 32 (.ret [])] }],
    []⟩
  publicInput := [(4294967296, 0, 0), (32, 0, 0)]
  streams := [("m", [[(1, 0, 0)]]), ("n", [[(32, 0, 0)]])]

/-- The program `scoping`. -/
def prog_scoping : TestProgram where
  name := "scoping"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 12 (.let_ "x" (.gpow 3)),
        .mk 13 (.assertLt (.var "x") (.const 8)),
        .mk 14 (.let_ "v" (.lit 5)),
        .mk 15 (.let_ "k" (.lit 2)),
        .mk 16 (.ite true (.var "x") (.gpow 3) [
          .mk 17 (.let_ "v" (.lit 7)),
          .mk 18 (.assertEq (.var "v") (.lit 7)),
          .mk 19 (.assertLt (.var "x") (.const 8))] [] false),
        .mk 20 (.assertEq (.var "v") (.lit 5)),
        .mk 21 (.ite false (.var "x") (.gpow 3) [
          .mk 22 (.let_ "k" (.var "x")),
          .mk 23 (.assertLt (.var "x") (.const 16))] [] false),
        .mk 24 (.let_ "sb" (.stackBuf 4)),
        .mk 25 (.store (.var "sb") (.var "k") (.lit 9)),
        .mk 26 (.assertLt (.var "x") (.const 16)),
        .mk 27 (.let_ "y" (.lit 3)),
        .mk 28 (.let_ "y" (.mul (.var "y") .gen)),
        .mk 29 (.assertEq (.var "y") (.lit 6)),
        .mk 30 (.let_ "p" (.gpow 0)),
        .mk 31 (.store (.var "p") (.lit 1) (.index (.var "sb") (.lit 2))),
        .mk 32 (.store (.var "p") .gen (.var "y")),
        .mk 33 (.ret [])] }],
    []⟩
  publicInput := [(9, 0, 0), (6, 0, 0)]
  streams := []

/-- The program `unroll`. -/
def prog_unroll : TestProgram where
  name := "unroll"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 13 (.let_ "sb" (.stackBuf 8)),
        .mk 14 (.store (.var "sb") (.lit 0) (.lit 1)),
        .mk 15 (.unroll "i" (.lit 0) (.lit 7) [
          .mk 16 (.store (.var "sb") (.add (.var "i") (.lit 1)) (.mul (.index (.var "sb") (.var "i")) .gen))]),
        .mk 17 (.assertEq (.index (.var "sb") (.lit 7)) (.gpow 7)),
        .mk 18 (.let_ "buf" (.heapBuf 8)),
        .mk 19 (.store (.var "buf") (.lit 1) (.lit 5)),
        .mk 20 (.store (.var "buf") .gen (.lit 7)),
        .mk 21 (.call "chain" [(.var "buf"), (.lit 3)]),
        .mk 22 (.let_ "p" (.gpow 0)),
        .mk 23 (.store (.var "p") (.lit 1) (.index (.var "buf") (.gpow 6))),
        .mk 24 (.store (.var "p") .gen (.index (.var "buf") (.gpow 7))),
        .mk 25 (.ret [])] }, 
    { name := "chain", params := [⟨"buf", (.runtime .scalar)⟩, ⟨"n", .const⟩], returnShapes := [],
      inline := false,
      body := [
        .mk 29 (.unroll "i" (.lit 0) (.var "n") [
          .mk 30 (.call "keccak" [(.slice (.var "buf") (.mul (.var "i") (.lit 2)) (.add (.mul (.var "i") (.lit 2)) (.lit 2))), (.slice (.var "buf") (.mul (.var "i") (.lit 2)) (.add (.mul (.var "i") (.lit 2)) (.lit 2))), (.slice (.var "buf") (.add (.mul (.var "i") (.lit 2)) (.lit 2)) (.add (.mul (.var "i") (.lit 2)) (.lit 4)))])]),
        .mk 31 (.ret [])] }],
    []⟩
  publicInput := [(9965072543559310962, 1476713437931028367, 0), (15038022416799512296, 6478900027803842741, 0)]
  streams := []

/-- The program `wots_walk`. -/
def prog_wots_walk : TestProgram where
  name := "wots_walk"
  program := ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 15 (.let_ "buf" (.heapBuf 16)),
        .mk 16 (.store (.var "buf") (.lit 1) (.lit 5)),
        .mk 17 (.store (.var "buf") .gen (.lit 7)),
        .mk 18 (.let_ "d" (.gpow 2)),
        .mk 19 (.assertLt (.var "d") (.const 4)),
        .mk 20 (.match_ [(.var "t0"), (.var "t1")] (.var "d") [
          (.call "walk" [(.var "buf"), (.lit 0)]),
          (.call "walk" [(.var "buf"), (.lit 1)]),
          (.call "walk" [(.var "buf"), (.lit 2)]),
          (.call "walk" [(.var "buf"), (.lit 3)])]),
        .mk 21 (.ite false (.var "d") (.gpow 2) [
          .mk 22 (.assertEq (.lit 1) (.lit 0))] [] false),
        .mk 23 (.let_ "v" (.stackBuf 2)),
        .mk 24 (.store (.var "v") (.lit 0) (.var "t0")),
        .mk 25 (.store (.var "v") (.lit 1) (.var "t1")),
        .mk 26 (.call "keccak" [(.slice (.var "buf") (.lit 2) (.lit 4)), (.slice (.var "buf") (.lit 2) (.lit 4)), (.var "v")]),
        .mk 27 (.let_ "p" (.gpow 0)),
        .mk 28 (.store (.var "p") (.lit 1) (.var "t0")),
        .mk 29 (.store (.var "p") .gen (.var "t1")),
        .mk 30 (.ret [])] }, 
    { name := "walk", params := [⟨"buf", (.runtime .scalar)⟩, ⟨"n", .const⟩], returnShapes := [.scalar, .scalar],
      inline := false,
      body := [
        .mk 34 (.let_ "p" (.lit 1)),
        .mk 35 (.unroll "i" (.lit 0) (.var "n") [
          .mk 36 (.call "keccak" [(.slice (.var "buf") (.mul (.var "i") (.lit 2)) (.add (.mul (.var "i") (.lit 2)) (.lit 2))), (.slice (.var "buf") (.mul (.var "i") (.lit 2)) (.add (.mul (.var "i") (.lit 2)) (.lit 2))), (.slice (.var "buf") (.add (.mul (.var "i") (.lit 2)) (.lit 2)) (.add (.mul (.var "i") (.lit 2)) (.lit 4)))]),
          .mk 37 (.let_ "p" (.mul (.mul (.var "p") .gen) .gen))]),
        .mk 38 (.ret [(.index (.var "buf") (.var "p")), (.index (.var "buf") (.mul (.var "p") .gen))])] }],
    []⟩
  publicInput := [(5424567347477364969, 11320273246001258297, 0), (13399249004939818843, 6414592463089217630, 0)]
  streams := []

/-- The program `zero_power`. -/
def prog_zero_power : TestProgram where
  name := "zero_power"
  program := ⟨[
    { name := "one", params := [], returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 11 (.letHintWitness "x" "x"),
        .mk 12 (.assertEq (.var "x") (.lit 1)),
        .mk 13 (.ret [(.var "x")])] }, 
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 17 (.let_ "y" (.pow (.call "one" []) (.lit 0))),
        .mk 18 (.letHintWitness "z" "x"),
        .mk 19 (.let_ "p" (.gpow 0)),
        .mk 20 (.store (.var "p") (.lit 1) (.var "z")),
        .mk 21 (.store (.var "p") .gen (.var "y")),
        .mk 22 (.ret [])] }],
    []⟩
  publicInput := [(5, 0, 0), (1, 0, 0)]
  streams := [("x", [[(1, 0, 0)], [(5, 0, 0)]])]

/-- Every test program. -/
def all : List TestProgram := [prog_conditionals, prog_const_params, prog_fibonacci, prog_hash_heap_chain, prog_hash_slices, prog_heapbuf_dyn, prog_hint, prog_identities, prog_inline, prog_loop_scopes, prog_match, prog_match_arms, prog_match_builtin, prog_nested, prog_range_wide, prog_runtime_loop, prog_scoping, prog_unroll, prog_wots_walk, prog_zero_power]

end LeanVMTests.Guest.Programs
