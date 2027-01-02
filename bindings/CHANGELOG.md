# Changelog

## [0.28.1](https://github.com/leanEthereum/leanVM/compare/bindings-v0.28.0...bindings-v0.28.1) (2027-01-02)


### Bug Fixes

* small prover fixes ([#1313](https://github.com/leanEthereum/leanVM/issues/1313)) ([67b2027](https://github.com/leanEthereum/leanVM/commit/67b20275906fca6bb3487fc24986bbd7074087c4))

## [0.28.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.27.1...bindings-v0.28.0) (2027-01-01)


### ⚠ BREAKING CHANGES

* SEVERITY.md, and fixes to the prover, the bindings and the release jobs ([#1306](https://github.com/leanEthereum/leanVM/issues/1306))
* **bindings:** aggregate data-availability blobs ([#1305](https://github.com/leanEthereum/leanVM/issues/1305))
* **bindings:** an aggregation takes its proof's rate ([#1302](https://github.com/leanEthereum/leanVM/issues/1302))

### Features

* allow empty aggregations, prove aggregate completeness ([#1290](https://github.com/leanEthereum/leanVM/issues/1290)) ([e8ad613](https://github.com/leanEthereum/leanVM/commit/e8ad6137b51633eb05a65f847fb55eeacc656166))
* **bindings:** aggregate data-availability blobs ([#1305](https://github.com/leanEthereum/leanVM/issues/1305)) ([0a05cdd](https://github.com/leanEthereum/leanVM/commit/0a05cdd5796a5a8ae2e435e70a00b1faa2937501))
* **bindings:** an aggregation takes its proof's rate ([#1302](https://github.com/leanEthereum/leanVM/issues/1302)) ([3236a95](https://github.com/leanEthereum/leanVM/commit/3236a956d1354ec45924e8fd53c5c5c1c3f4bd8b))
* **protocol:** a 2^32 stack, an 800,000 node budget and leanPCS statements of 64 claims ([#1280](https://github.com/leanEthereum/leanVM/issues/1280)) ([80f9566](https://github.com/leanEthereum/leanVM/commit/80f9566a8cb9cfd6a6dbfd6e37da28bc520c2fd3))
* **protocol:** a KECCAK state in twelve words ([#1303](https://github.com/leanEthereum/leanVM/issues/1303)) ([4a8943c](https://github.com/leanEthereum/leanVM/commit/4a8943c6629e191cfcbb4a49b869a1bb81ba6232))
* **protocol:** a level-0 Merkle leaf is the committed lanes, lane 0 first ([#1289](https://github.com/leanEthereum/leanVM/issues/1289)) ([eaeedfd](https://github.com/leanEthereum/leanVM/commit/eaeedfd157f522dfd3e15c6dee6c056decc43a07))
* **protocol:** DEREF stores a local word, no store modes ([#1294](https://github.com/leanEthereum/leanVM/issues/1294)) ([9f8297c](https://github.com/leanEthereum/leanVM/commit/9f8297c52c2e6c533b3d509dd311bb0dda394898))
* **protocol:** KECCAK reads and writes words that hold n bytes ([#1300](https://github.com/leanEthereum/leanVM/issues/1300)) ([c5ddd37](https://github.com/leanEthereum/leanVM/commit/c5ddd3713a22a25046ecc86b16c1708661864baa))
* **protocol:** LeanDA at 160 bits, SHAKE256-320 digests ([#1293](https://github.com/leanEthereum/leanVM/issues/1293)) ([0ec93dd](https://github.com/leanEthereum/leanVM/commit/0ec93dd9bb7bd904f4ee869e609b8425db24bfa5))
* **protocol:** leanPCS at 67e63be, a commitment of its root alone ([#1286](https://github.com/leanEthereum/leanVM/issues/1286)) ([982946b](https://github.com/leanEthereum/leanVM/commit/982946bf6b0b49253ab427531560723dc5967a58))
* **protocol:** the public input as two boundary reads on the bus ([#1298](https://github.com/leanEthereum/leanVM/issues/1298)) ([263443b](https://github.com/leanEthereum/leanVM/commit/263443b6e38370ca75b7b2443a6ceab90a798ac5))


### Bug Fixes

* SEVERITY.md, and fixes to the prover, the bindings and the release jobs ([#1306](https://github.com/leanEthereum/leanVM/issues/1306)) ([504f315](https://github.com/leanEthereum/leanVM/commit/504f3151f004aa73e5bd4a1234752c9703be94fd))

## [0.27.1](https://github.com/leanEthereum/leanVM/compare/bindings-v0.27.0...bindings-v0.27.1) (2026-12-28)


### Bug Fixes

* **prover:** no illegal instruction on CPUs without a CPU tier's features ([#1275](https://github.com/leanEthereum/leanVM/issues/1275)) ([91052f5](https://github.com/leanEthereum/leanVM/commit/91052f5afc88cf2befb010a3e783a8f21fa693bf))

## [0.27.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.26.0...bindings-v0.27.0) (2026-12-27)


### Features

* **formal:** prove the pinned leanVM verifier on x86-64 and AArch64 ([#1094](https://github.com/leanEthereum/leanVM/issues/1094)) ([652b0d5](https://github.com/leanEthereum/leanVM/commit/652b0d5b70044988073c5ebb1ae542adae741809))
* **protocol:** aggregate leanPCS openings ([#1251](https://github.com/leanEthereum/leanVM/issues/1251)) ([c9cce8b](https://github.com/leanEthereum/leanVM/commit/c9cce8b576e7cbe247771420091fde5c3e8febe9))
* **protocol:** batch the bus slots and the KECCAK words with fewer challenges ([#1239](https://github.com/leanEthereum/leanVM/issues/1239)) ([345fad6](https://github.com/leanEthereum/leanVM/commit/345fad6194756e5e690261baa7dfc9cd1eb75e1a))
* **protocol:** make the guest cheaper to prove ([#1258](https://github.com/leanEthereum/leanVM/issues/1258)) ([eb4376b](https://github.com/leanEthereum/leanVM/commit/eb4376b65a647e916d96cc12ddee3803f1796fa9))
* **protocol:** replace table constraints with a bus interaction ([#1237](https://github.com/leanEthereum/leanVM/issues/1237)) ([e3869eb](https://github.com/leanEthereum/leanVM/commit/e3869eba4a948d1f9156583ae060de658f0733a7))
* **protocol:** write the guest and its compiler in Lean ([#756](https://github.com/leanEthereum/leanVM/issues/756)) ([a6dbe02](https://github.com/leanEthereum/leanVM/commit/a6dbe02005b94faaf5a57adb9438e2455ae7bbfa))

## [0.26.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.25.0...bindings-v0.26.0) (2026-12-20)


### ⚠ BREAKING CHANGES

* **bindings:** a pruned leanXMSS key takes only b, as in lean-xmss@3b90ffe ([#1230](https://github.com/leanEthereum/leanVM/issues/1230))
* **protocol:** a node size budget, arity 32 ([#1223](https://github.com/leanEthereum/leanVM/issues/1223))

### Features

* **bindings:** a pruned leanXMSS key takes only b, as in lean-xmss@3b90ffe ([#1230](https://github.com/leanEthereum/leanVM/issues/1230)) ([ce9d18f](https://github.com/leanEthereum/leanVM/commit/ce9d18fe2679781bd3e575182234dc4372b176ea))
* **protocol:** a node size budget, arity 32 ([#1223](https://github.com/leanEthereum/leanVM/issues/1223)) ([029b584](https://github.com/leanEthereum/leanVM/commit/029b584a0d74aa62dd1868b7aabda2a5ed406f16))


### Bug Fixes

* **formal:** the front end follows nine rules of the compiler it did not ([#942](https://github.com/leanEthereum/leanVM/issues/942)) ([99ee34d](https://github.com/leanEthereum/leanVM/commit/99ee34df69311274ffe035f5bbf79dd07a436854))

## [0.25.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.24.0...bindings-v0.25.0) (2026-12-17)


### ⚠ BREAKING CHANGES

* **protocol:** leanXMSS at lean-xmss@627950c: key P ‖ root, big-endian leaf index, new context ([#1221](https://github.com/leanEthereum/leanVM/issues/1221))
* **protocol:** one prover ([#1210](https://github.com/leanEthereum/leanVM/issues/1210))
* **bindings:** require Nim 2.4.4 ([#1206](https://github.com/leanEthereum/leanVM/issues/1206))
* **formal:** leanXMSS signatures are 2264 bytes and hold their leaf index; `lpq_xmss_verify` loses its `leaf_index` argument.

### Features

* **lean_sphincs:** an expanded secret key keeps the top tree between signatures ([#1208](https://github.com/leanEthereum/leanVM/issues/1208)) ([e127aad](https://github.com/leanEthereum/leanVM/commit/e127aadded61a845a87b62f9332917eb5999423e))
* **protocol:** leanXMSS at lean-xmss@627950c: key P ‖ root, big-endian leaf index, new context ([#1221](https://github.com/leanEthereum/leanVM/issues/1221)) ([17e7af9](https://github.com/leanEthereum/leanVM/commit/17e7af99ca419f7a34a33e99d85ef976ae7e6a68))
* **protocol:** one prover ([#1210](https://github.com/leanEthereum/leanVM/issues/1210)) ([1dc2549](https://github.com/leanEthereum/leanVM/commit/1dc254984ed1ec6e8256bced8fe210871df777e2))
* **protocol:** the guest checks its children's proofs in a loop of their own and opens every WHIR query ([#1207](https://github.com/leanEthereum/leanVM/issues/1207)) ([825354e](https://github.com/leanEthereum/leanVM/commit/825354ef41b180dde936766b66b85cc57daaef29))


### Bug Fixes

* **zkdsl_compiler:** reject an empty element in a constant array ([#1018](https://github.com/leanEthereum/leanVM/issues/1018)) ([feca8da](https://github.com/leanEthereum/leanVM/commit/feca8daa8646980c8ef04e780bfdaeb1e126e569))


### Performance Improvements

* **experimental:** every target skips the bus's identity rows ([#1180](https://github.com/leanEthereum/leanVM/issues/1180)) ([2589fa8](https://github.com/leanEthereum/leanVM/commit/2589fa893c3876ef10f7c0b116ea686bbad27a7d))
* **experimental:** the L0 gathered NTT needs only PCLMULQDQ and transforms its last block in place ([#1216](https://github.com/leanEthereum/leanVM/issues/1216)) ([6a9824d](https://github.com/leanEthereum/leanVM/commit/6a9824d772cd1acac4d191fa9726515b159877db)), closes [#840](https://github.com/leanEthereum/leanVM/issues/840)
* **experimental:** two bus GKR rounds per pass over the tall layers ([#1214](https://github.com/leanEthereum/leanVM/issues/1214)) ([29cb7c5](https://github.com/leanEthereum/leanVM/commit/29cb7c5ee936c3915b255cc5b97bb01c09357cc1))


### Code Refactoring

* **formal:** reorganize /formal folder: Spec, Security, Bridge and Proofs + other simplifications ([#1006](https://github.com/leanEthereum/leanVM/issues/1006)) ([2387e21](https://github.com/leanEthereum/leanVM/commit/2387e214aa87b6205528b4a219b5d90f6835968e))


### Build System

* **bindings:** require Nim 2.4.4 ([#1206](https://github.com/leanEthereum/leanVM/issues/1206)) ([967bdf7](https://github.com/leanEthereum/leanVM/commit/967bdf71a6aea38f3e8d77277964729627d87ea4))

## [0.24.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.23.0...bindings-v0.24.0) (2026-12-15)


### ⚠ BREAKING CHANGES

* **protocol:** leanXMSS signatures are 2264 bytes and hold their leaf index; `lpq_xmss_verify` loses its `leaf_index` argument.

### Features

* **formal:** prove rustc's one-tree leanXMSS verifier at 144 bits on x86-64 and AArch64 ([#990](https://github.com/leanEthereum/leanVM/issues/990)) ([b860d7b](https://github.com/leanEthereum/leanVM/commit/b860d7bd6a56368b38743b9d2ec97869b73655db))
* **protocol:** 192-bit field, plain WHIR, 128-bit security ([#1160](https://github.com/leanEthereum/leanVM/issues/1160)) ([c2ca69c](https://github.com/leanEthereum/leanVM/commit/c2ca69cbaea2166008c0d869fe8e6061153d3adb))
* **protocol:** leanXMSS and leanSPHINCS at 160 bits ([#1182](https://github.com/leanEthereum/leanVM/issues/1182)) ([f8e8dad](https://github.com/leanEthereum/leanVM/commit/f8e8dad18eee9f80a6f8db914330e2791a1de0e0))
* **protocol:** the segment executor checks a loop's prediction before it dispatches, and a signature pops every chain's start in one entry ([#1128](https://github.com/leanEthereum/leanVM/issues/1128)) ([44a303f](https://github.com/leanEthereum/leanVM/commit/44a303ff23b86e6db5d5f55f0d9f358747e4bb2c))


### Bug Fixes

* **bindings:** bound FFI slice lengths and child count ([#1185](https://github.com/leanEthereum/leanVM/issues/1185)) ([38239ba](https://github.com/leanEthereum/leanVM/commit/38239baadd9b871b5f04c7afa9b9532f5b809f04))
* **experimental:** fall back to serial when a loop chunk reads a pending argument of the next chunk ([bc52cb9](https://github.com/leanEthereum/leanVM/commit/bc52cb9742ab423a57ce3322114b0e38b413270f))
* **formal:** the linked-ELF checkers reject a GOT slot inside PT_DYNAMIC ([#1122](https://github.com/leanEthereum/leanVM/issues/1122)) ([14f595e](https://github.com/leanEthereum/leanVM/commit/14f595eed72e942b271642134d14b288f0ba16d4))
* **zkdsl_compiler:** reject a parameter of main ([#1017](https://github.com/leanEthereum/leanVM/issues/1017)) ([ee8618e](https://github.com/leanEthereum/leanVM/commit/ee8618e28873bf00a783eeeb1c41b690ddda5469))


### Performance Improvements

* the provers' portable carry-less product is the verifier's ([#1091](https://github.com/leanEthereum/leanVM/issues/1091)) ([bdd6045](https://github.com/leanEthereum/leanVM/commit/bdd60457562067ed45e69f26b4444ae54c007b94))

## [0.23.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.22.0...bindings-v0.23.0) (2026-12-11)


### ⚠ BREAKING CHANGES

* **protocol:** 144-bit leanXMSS and leanSPHINCS, 36-byte messages, KECCAK value slots ([#1076](https://github.com/leanEthereum/leanVM/issues/1076))

### Features

* **bench:** measure leanXMSS and leanSPHINCS key generation and signing ([#1107](https://github.com/leanEthereum/leanVM/issues/1107)) ([e45d0e4](https://github.com/leanEthereum/leanVM/commit/e45d0e4edb9bf7a6d7f319b1d760f3ab27331b32))
* **bindings:** release memory after each aggregation, add warm_memory ([#1069](https://github.com/leanEthereum/leanVM/issues/1069)) ([1224eea](https://github.com/leanEthereum/leanVM/commit/1224eea387755ef5903fac5a47a16f6259813715))
* **formal,bindings:** prove the leanSPHINCS verifier's x86-64 and AArch64 machine code and link it into the Linux bindings ([#946](https://github.com/leanEthereum/leanVM/issues/946)) ([f41369f](https://github.com/leanEthereum/leanVM/commit/f41369fe80181107bb76306d76f0ed43abc364c1))
* **formal:** the schemes' API on bytes ([#1037](https://github.com/leanEthereum/leanVM/issues/1037)) ([471cdc5](https://github.com/leanEthereum/leanVM/commit/471cdc5c34bc4b9e51cec6bb7d8bec143f910af8))
* **formal:** the statement on Lean core alone ([#1048](https://github.com/leanEthereum/leanVM/issues/1048)) ([abddb87](https://github.com/leanEthereum/leanVM/commit/abddb8746fca281c0e8b1a010bd9d46ca62e1908))
* **protocol:** 144-bit leanXMSS and leanSPHINCS, 36-byte messages, KECCAK value slots ([#1076](https://github.com/leanEthereum/leanVM/issues/1076)) ([ae8153d](https://github.com/leanEthereum/leanVM/commit/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0))
* **python:** publish Windows ARM64 wheels ([#1067](https://github.com/leanEthereum/leanVM/issues/1067)) ([4469cd4](https://github.com/leanEthereum/leanVM/commit/4469cd4f8c263577bcb69977da9f9a2756101ab3))


### Bug Fixes

* **bindings:** link the x86-64 Linux extensions with entry 0 on a read-only page ([#1081](https://github.com/leanEthereum/leanVM/issues/1081)) ([c71d034](https://github.com/leanEthereum/leanVM/commit/c71d034564a8ca8ce1108663ac7c17e0debb9cf5))
* **bindings:** release memory 12 seconds after the last aggregation ([c2212e5](https://github.com/leanEthereum/leanVM/commit/c2212e53beb1cfdc6c42cf9e6e67ff2a7132ec49))
* **bindings:** write native output pointers without making references ([#1039](https://github.com/leanEthereum/leanVM/issues/1039)) ([90b6036](https://github.com/leanEthereum/leanVM/commit/90b60368c9099a9ed9cf7e02893d3b5b6a087097))


### Performance Improvements

* **experimental:** the NEON skip_row interleaves no lanes and adds its terms with xor3_u64 ([#1025](https://github.com/leanEthereum/leanVM/issues/1025)) ([f182361](https://github.com/leanEthereum/leanVM/commit/f18236100a90cc7f1ddfb4cd31185893b75c7fcb))

## [0.22.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.21.0...bindings-v0.22.0) (2026-12-06)


### ⚠ BREAKING CHANGES

* **protocol:** check the deferred bytecode value after the stark proof

### Features

* **protocol:** check the deferred bytecode value after the stark proof ([deb6d32](https://github.com/leanEthereum/leanVM/commit/deb6d326566e426888c6207ff6fcb6d854450845))
* **protocol:** proofs as bytes, with pruned Merkle openings ([#1024](https://github.com/leanEthereum/leanVM/issues/1024)) ([efe5a08](https://github.com/leanEthereum/leanVM/commit/efe5a080c1738b5f2aff34677fea49957074f5aa))


### Bug Fixes

* **node:** reject a panic in the synchronous verify functions instead of aborting ([#1031](https://github.com/leanEthereum/leanVM/issues/1031)) ([10499f8](https://github.com/leanEthereum/leanVM/commit/10499f8e376815587f118e23043668677c89b717))
* **python:** bump pyo3 to 0.29.3 ([#1032](https://github.com/leanEthereum/leanVM/issues/1032)) ([5fecef9](https://github.com/leanEthereum/leanVM/commit/5fecef96ecb036ef32ee002b8785e08f7f5e56b5))
* **verifier:** check the bytecode value at the end (similar to previous commit, the goal is to harden the verifier (making it less DOS-able)) ([c1894df](https://github.com/leanEthereum/leanVM/commit/c1894dfcbb69dbb3ae4ef2b8aba85e43a6a31120))

## [0.21.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.20.0...bindings-v0.21.0) (2026-12-05)


### Features

* **protocol:** leanXMSS is one tree of height 32 ([#1019](https://github.com/leanEthereum/leanVM/issues/1019)) ([2af6d8f](https://github.com/leanEthereum/leanVM/commit/2af6d8f490ec198bed25d87948c89bd896b87832))

## [0.20.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.19.2...bindings-v0.20.0) (2026-12-04)


### ⚠ BREAKING CHANGES

* **lean_vrf:** a VRF key is the specification's whole tree by default; a pruned one is explicit

### Features

* **lean_vrf:** a VRF key is the specification's whole tree by default; a pruned one is explicit ([2d6d872](https://github.com/leanEthereum/leanVM/commit/2d6d8724e62a96708d6749cd66e4adc6ae887000))
* **protocol:** make the Lean build faster ([#894](https://github.com/leanEthereum/leanVM/issues/894)) ([93d7c52](https://github.com/leanEthereum/leanVM/commit/93d7c52fc2c35974592f32b6b8a331df8cc6dcf9))
* set_low_memory(bool) ([58e2919](https://github.com/leanEthereum/leanVM/commit/58e2919feb0bdcd2acfc9919c8c4fdd6fe3250d3))


### Bug Fixes

* **aggregation:** a DA root whose digest is zero takes the node's own slot, as formal/'s daPick ([c9f841e](https://github.com/leanEthereum/leanVM/commit/c9f841e1c3737a681cf4d2e09ec9621cd309f330))
* **aggregation:** refuse an OutputClaims::Only request whose lists are not strictly sorted ([#913](https://github.com/leanEthereum/leanVM/issues/913)) ([cb7f754](https://github.com/leanEthereum/leanVM/commit/cb7f754373cebb38760540ec449557c55540875d))
* **bindings:** ship license notices in package distributions ([#940](https://github.com/leanEthereum/leanVM/issues/940)) ([25cca51](https://github.com/leanEthereum/leanVM/commit/25cca513a3fd637c8d843e5c0d43c814e6179079))
* **experimental:** opening a streaming region is unsafe ([8039b4e](https://github.com/leanEthereum/leanVM/commit/8039b4edfc8e4b2465dbe8196493ac1837241320))
* **experimental:** size the pool from its initializing thread affinity ([#923](https://github.com/leanEthereum/leanVM/issues/923)) ([5a42100](https://github.com/leanEthereum/leanVM/commit/5a42100191b31fc050fdf6548e56742ff8886431))
* **keccak_gkr:** a round at a zero claim coordinate sums its value at one ([#977](https://github.com/leanEthereum/leanVM/issues/977)) ([5983e44](https://github.com/leanEthereum/leanVM/commit/5983e44feabdfaf61ee8935f534a6ca5791a344b))
* **lean_vm_core:** a hint's start bit does not wrap past 2^32 ([#926](https://github.com/leanEthereum/leanVM/issues/926)) ([6e64720](https://github.com/leanEthereum/leanVM/commit/6e64720409df52073794fb4780d7dc266b1fa900))
* **lean_vm_core:** prove a DEREF whose o2 exceeds the cells its run used ([#976](https://github.com/leanEthereum/leanVM/issues/976)) ([116dd1e](https://github.com/leanEthereum/leanVM/commit/116dd1eb00dc1cfd78b231c877d1bf120de1deea))
* **node:** reject native worker panics instead of aborting ([#937](https://github.com/leanEthereum/leanVM/issues/937)) ([549c4e5](https://github.com/leanEthereum/leanVM/commit/549c4e54caac980e4881973b392a6fa3962c4b7f))
* **parallel:** abort when a pool worker cannot be spawned ([c8e6f75](https://github.com/leanEthereum/leanVM/commit/c8e6f7554787a498917113a179fdff6bc5f9a4e8))
* **pcs:** a twiddle table transforms exactly its own domain ([a3c75cd](https://github.com/leanEthereum/leanVM/commit/a3c75cdeb009e21bf42b96ead43ec56ed9f357a4))
* **zkdsl_compiler:** cap match arms and keccak_cells comprehensions ([30bc8f1](https://github.com/leanEthereum/leanVM/commit/30bc8f191a3374150c7bb4bc697d5c876f3c0908))
* **zkdsl_compiler:** cap unroll copies ([fa6a75e](https://github.com/leanEthereum/leanVM/commit/fa6a75e6deba09daa1728c23604fb1ed63bc052c))
* **zkdsl_compiler:** no overflow counting a constant loop's frames ([1fa345a](https://github.com/leanEthereum/leanVM/commit/1fa345a96d388d247e2ca0f110479b9ac328b4bc))
* **zkdsl_compiler:** no overflow measuring a keccak message ([565c720](https://github.com/leanEthereum/leanVM/commit/565c72051cc4c1893231a8045ebff3f2955c411d))
* **zkdsl_compiler:** preserve full-width named Const arguments ([#924](https://github.com/leanEthereum/leanVM/issues/924)) ([8f8dd99](https://github.com/leanEthereum/leanVM/commit/8f8dd9980144bcec3bf931fbe229bf8aae591f08))
* **zkdsl_compiler:** refuse an integer digit start past u32, not read it as a field value ([#931](https://github.com/leanEthereum/leanVM/issues/931)) ([104d2ee](https://github.com/leanEthereum/leanVM/commit/104d2eea44567887303a8645a50ebb15682f1658))
* **zkdsl_compiler:** reject a binding called GEN ([#934](https://github.com/leanEthereum/leanVM/issues/934)) ([b1b9b94](https://github.com/leanEthereum/leanVM/commit/b1b9b9470a29c8e8c8ce0d8f10abd686592c25f9))
* **zkdsl_compiler:** reject a function named like a top-level constant ([#935](https://github.com/leanEthereum/leanVM/issues/935)) ([dae5598](https://github.com/leanEthereum/leanVM/commit/dae559893c51f130439d984e8d500639b93dabdb))
* **zkdsl_compiler:** reject a return value in main ([#936](https://github.com/leanEthereum/leanVM/issues/936)) ([8779eca](https://github.com/leanEthereum/leanVM/commit/8779ecaf852acd959892ce6f4e7f5dd7a1746a52))
* **zkdsl_compiler:** reject control characters and non-ASCII names, which Python reads otherwise ([#915](https://github.com/leanEthereum/leanVM/issues/915)) ([55effda](https://github.com/leanEthereum/leanVM/commit/55effda54fdeb9b786af854c3d7c79a1c34fda34))
* **zkdsl_compiler:** reject string syntax that Python reads otherwise ([#933](https://github.com/leanEthereum/leanVM/issues/933)) ([e92bc93](https://github.com/leanEthereum/leanVM/commit/e92bc9308e08a8aeca361c4b10c29153d168264f))


### Performance Improvements

* **formal:** 13% fewer Lean build instructions, peak module memory 37.9 GB to 7.6 GB ([#993](https://github.com/leanEthereum/leanVM/issues/993)) ([d322871](https://github.com/leanEthereum/leanVM/commit/d3228718029c792de015f75f469624ba2ac8f080))
* **formal:** faster Lean build: every guest function on the verified emitter, kernel-cost fixes ([#957](https://github.com/leanEthereum/leanVM/issues/957)) ([bf12670](https://github.com/leanEthereum/leanVM/commit/bf12670566d87b623d5d66f362558a754e01a342))
* **pcs:** keep the L0 codeword up to 4 GiB ([#986](https://github.com/leanEthereum/leanVM/issues/986)) ([3af32c7](https://github.com/leanEthereum/leanVM/commit/3af32c76ee3ac16e91212876dc48ff6d2e9bd28c))

## [0.19.2](https://github.com/leanEthereum/leanVM/compare/bindings-v0.19.1...bindings-v0.19.2) (2026-11-28)


### Bug Fixes

* **bindings:** calls on one Go key or aggregate run in parallel ([#908](https://github.com/leanEthereum/leanVM/issues/908)) ([307a254](https://github.com/leanEthereum/leanVM/commit/307a254990389244bc2a2db33daa590e076d30aa))
* **bindings:** copies of a Go key or aggregate share one native handle ([ce9e304](https://github.com/leanEthereum/leanVM/commit/ce9e30424a0b2911817d3233c0ac7b3e513d91f5))
* **zkdsl_compiler:** a fused match evaluates its selector before the shared arguments ([#904](https://github.com/leanEthereum/leanVM/issues/904)) ([a60d88c](https://github.com/leanEthereum/leanVM/commit/a60d88cadbd43076a726839936b9aa7220bb8a62))
* **zkdsl_compiler:** accept only the documented snark_lib imports ([#905](https://github.com/leanEthereum/leanVM/issues/905)) ([124f894](https://github.com/leanEthereum/leanVM/commit/124f894cb5834bb689da68914654194dce339f0d))
* **zkdsl_compiler:** place a hoisted HeapBuf on every path and in allocation order ([29483d6](https://github.com/leanEthereum/leanVM/commit/29483d69b28762464f783277d210db7fc5e03a1c))

## [0.19.1](https://github.com/leanEthereum/leanVM/compare/bindings-v0.19.0...bindings-v0.19.1) (2026-11-27)


### Performance Improvements

* **lean_vrf:** hash whole subtrees in batches ([fdd593c](https://github.com/leanEthereum/leanVM/commit/fdd593cb6c207b21cb824db5bd19311e67e0a8aa))

## [0.19.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.18.0...bindings-v0.19.0) (2026-11-26)


### ⚠ BREAKING CHANGES

* `lean_xmss::MAX_CACHED_BOTTOM_TREES` (and its `lean_vm::lean_xmss` re-export) is renamed `DEFAULT_BOTTOM_TREE_CACHE_SIZE`.

### Features

* leanXMSS keys cache 8 bottom trees by default, tunable per key ([3d84ffc](https://github.com/leanEthereum/leanVM/commit/3d84ffc3c866d66f4c632848f8fc6f30a3350f76))
* PROTOCOL_VERSION ([3f51bd5](https://github.com/leanEthereum/leanVM/commit/3f51bd5cd4ace29196705369cf2934fedc3af922))


### Bug Fixes

* **experimental:** type unwritten buffers as MaybeUninit ([20a75c1](https://github.com/leanEthereum/leanVM/commit/20a75c102288b6016b5ff8057f8c51c80a222f77))


### Performance Improvements

* **aggregation:** skip the top leanXMSS layer's walk in its hints ([12d9a7d](https://github.com/leanEthereum/leanVM/commit/12d9a7d2da1de41227ca37919705c21522f8849f))
* **lean_xmss:** hash a signature's chain steps in batches ([c5a6c88](https://github.com/leanEthereum/leanVM/commit/c5a6c88f7c494694815cb06e8b6a63b99e4505cc))

## [0.18.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.17.0...bindings-v0.18.0) (2026-11-24)


### Features

* setup picks the experimental prover's CPU tier ([c0fc37f](https://github.com/leanEthereum/leanVM/commit/c0fc37f24d53bf347e2642d5f6ceba687e70ecf3))


### Performance Improvements

* faster XMSS key generation and signing ([#859](https://github.com/leanEthereum/leanVM/issues/859)) ([fef5de5](https://github.com/leanEthereum/leanVM/commit/fef5de5088e6abbe17db7f2f9be663e85d4e4c8c))

## [0.17.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.16.0...bindings-v0.17.0) (2026-11-24)


### ⚠ BREAKING CHANGES

* the bindings' Sidecar API is replaced by in-process aggregate/from_bytes and setup(threads); the leanvm-sidecar binary and lean_vm's `sidecar` feature are removed.

### Features

* bindings prove in-process with jemalloc and runtime CPU tiers; remove the sidecar ([#848](https://github.com/leanEthereum/leanVM/issues/848)) ([be190e9](https://github.com/leanEthereum/leanVM/commit/be190e90a2797dd2a0778ff483554e6446536c49))
* **bindings:** .NET bindings, packaged for NuGet as Ethereum.LeanPq ([#854](https://github.com/leanEthereum/leanVM/issues/854)) ([6337032](https://github.com/leanEthereum/leanVM/commit/63370326843afc1246e00f9a70b7527cff205b01))

## [0.16.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.15.0...bindings-v0.16.0) (2026-11-20)


### Features

* VRF tree, with pruning + with a cached middle layer ([#805](https://github.com/leanEthereum/leanVM/issues/805)) ([c38f2ba](https://github.com/leanEthereum/leanVM/commit/c38f2bac8ec30f1ab1d6e5d55908be2377abdc77))


### Bug Fixes

* staged native archives carry no LLVM bitcode, which Go 1.27 refuses ([41ca15b](https://github.com/leanEthereum/leanVM/commit/41ca15b4fd3c5830fca434ec2f78aa49a709d80d))

## [0.15.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.14.0...bindings-v0.15.0) (2026-11-20)


### ⚠ BREAKING CHANGES

* leanXMSS keys store 2^8 nodes per tree and cache 4 bottom trees (at most 20 KiB of cache per key)

### Features

* leanXMSS keys store 2^8 nodes per tree and cache 4 bottom trees (at most 20 KiB of cache per key) ([3c48956](https://github.com/leanEthereum/leanVM/commit/3c48956771ac909669b7ee54110170dbb6f21339))

## [0.14.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.13.1...bindings-v0.14.0) (2026-11-20)


### Features

* leanXMSS keys store 2^10 nodes per tree, and load from their tree cache ([#802](https://github.com/leanEthereum/leanVM/issues/802)) ([5b43139](https://github.com/leanEthereum/leanVM/commit/5b43139d50272f996ca884669b1d51555af1f35d))

## [0.13.1](https://github.com/leanEthereum/leanVM/compare/bindings-v0.13.0...bindings-v0.13.1) (2026-11-20)


### Bug Fixes

* add leanvm-sidecar --version ([8895fd1](https://github.com/leanEthereum/leanVM/commit/8895fd13d33acd90192f5d3ccc2f11f2332ce72e))

## [0.13.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.12.0...bindings-v0.13.0) (2026-11-19)


### ⚠ BREAKING CHANGES

* aggregate(), setup() and Aggregate.from_bytes are replaced by Sidecar.aggregate and Sidecar.verify on a running leanvm-sidecar (Unix only); the C ABI's aggregate calls take a sidecar handle.

### Features

* bindings: aggregate/verify through a leanVM sidecar instead of in-process ([#804](https://github.com/leanEthereum/leanVM/issues/804)) ([dbd30ec](https://github.com/leanEthereum/leanVM/commit/dbd30ec2c6f2475b4e996994f80b1ee5404ea1c2))

## [0.12.0](https://github.com/leanEthereum/leanVM/compare/bindings-v0.11.1...bindings-v0.12.0) (2026-11-19)


### ⚠ BREAKING CHANGES

* the Go module is leanvm.org/go, the Nim package is bindings/nim at tag bindings-vX.Y.Z (`?subdir=bindings/nim`), and an aggregate from 0.11.x and one from 0.12.0 reject each other.

### Features

* move the bindings into leanVM ([#789](https://github.com/leanEthereum/leanVM/issues/789)) ([39acb3f](https://github.com/leanEthereum/leanVM/commit/39acb3fe0c19586767075733496cb5ee6d7ce3c1))

## [0.11.1](https://github.com/ethereum/lean-pq-bindings/compare/v0.11.0...v0.11.1) (2026-11-19)


### Bug Fixes

* **go:** read native error messages on the failing call's OS thread ([#52](https://github.com/ethereum/lean-pq-bindings/issues/52)) ([d7a77e8](https://github.com/ethereum/lean-pq-bindings/commit/d7a77e8ad042d97b21eca8722e573dc22aaffe53))


### Performance Improvements

* aggregate with leanVM's experimental prover ([#54](https://github.com/ethereum/lean-pq-bindings/issues/54)) ([142a54a](https://github.com/ethereum/lean-pq-bindings/commit/142a54a627c94d1cc0bce2942bcba0234aaa34a1))

## [0.11.0](https://github.com/ethereum/lean-pq-bindings/compare/v0.10.1...v0.11.0) (2026-11-18)


### ⚠ BREAKING CHANGES

* update leanVM to 28368657 with proof-only aggregates ([#53](https://github.com/ethereum/lean-pq-bindings/issues/53))

### Features

* **nim:** add Nim bindings with Nimble packaging ([#50](https://github.com/ethereum/lean-pq-bindings/issues/50)) ([1663509](https://github.com/ethereum/lean-pq-bindings/commit/1663509ec6b503bf9c267da1e2d313ee77c6c12a))
* update leanVM to 28368657 with proof-only aggregates ([#53](https://github.com/ethereum/lean-pq-bindings/issues/53)) ([9b6dcd3](https://github.com/ethereum/lean-pq-bindings/commit/9b6dcd3c1465f93597cba514f78ce63e9287a59d))

## [0.10.1](https://github.com/ethereum/lean-pq-bindings/compare/v0.10.0...v0.10.1) (2026-11-16)


### Bug Fixes

* **zig:** link the Windows synchronization library ([#48](https://github.com/ethereum/lean-pq-bindings/issues/48)) ([a6e3827](https://github.com/ethereum/lean-pq-bindings/commit/a6e382705f8ac41bc8ccbf97131508bb824f1996))

## [0.10.0](https://github.com/ethereum/lean-pq-bindings/compare/v0.9.0...v0.10.0) (2026-11-16)


### ⚠ BREAKING CHANGES

* update leanVM to 5e3ade21 for its FIPS 205 leanSPHINCS layout ([#45](https://github.com/ethereum/lean-pq-bindings/issues/45))

### Features

* update leanVM to 5e3ade21 for its FIPS 205 leanSPHINCS layout ([#45](https://github.com/ethereum/lean-pq-bindings/issues/45)) ([1b8f279](https://github.com/ethereum/lean-pq-bindings/commit/1b8f2792499af2ffb438da6cf7cc8de43263c332))

## [0.9.0](https://github.com/ethereum/lean-pq-bindings/compare/v0.8.0...v0.9.0) (2026-11-04)


### ⚠ BREAKING CHANGES

* update leanVM to ed7d2b9 and its new leanSPHINCS ([#44](https://github.com/ethereum/lean-pq-bindings/issues/44))

### Features

* **rust:** expose the leanXMSS lifetime as xmss::LOG_LIFETIME ([#42](https://github.com/ethereum/lean-pq-bindings/issues/42)) ([0cc7bc6](https://github.com/ethereum/lean-pq-bindings/commit/0cc7bc6c7de965ce166498546b2a549dac65ca1d))
* update leanVM to ed7d2b9 and its new leanSPHINCS ([#44](https://github.com/ethereum/lean-pq-bindings/issues/44)) ([f262172](https://github.com/ethereum/lean-pq-bindings/commit/f262172eb107ebaa102938d958f27e6aad571270))

## [0.8.0](https://github.com/ethereum/lean-pq-bindings/compare/v0.7.0...v0.8.0) (2026-10-28)


### ⚠ BREAKING CHANGES

* **rust:** rebuild the Rust facade with typed errors ([#39](https://github.com/ethereum/lean-pq-bindings/issues/39))

### Features

* **rust:** make leanVM aggregation an optional default feature ([#41](https://github.com/ethereum/lean-pq-bindings/issues/41)) ([39cd44b](https://github.com/ethereum/lean-pq-bindings/commit/39cd44bd9bbe558b946abea257a6b77750cc6620))


### Code Refactoring

* **rust:** rebuild the Rust facade with typed errors ([#39](https://github.com/ethereum/lean-pq-bindings/issues/39)) ([03d576e](https://github.com/ethereum/lean-pq-bindings/commit/03d576ec7b958d03ffc963a5ecb6b86d64a19bf0))

## [0.7.0](https://github.com/ethereum/lean-pq-bindings/compare/v0.6.2...v0.7.0) (2026-10-27)


### Features

* Windows x86-64 for every binding, and a Go module that needs no Rust ([#37](https://github.com/ethereum/lean-pq-bindings/issues/37)) ([5d6313c](https://github.com/ethereum/lean-pq-bindings/commit/5d6313c4e76184ac3f390f6b90e99aab23644d3c))

## [0.6.2](https://github.com/ethereum/lean-pq-bindings/compare/v0.6.1...v0.6.2) (2026-10-27)


### Documentation

* **python:** point to the Node.js, Java, and Zig packages ([b33080e](https://github.com/ethereum/lean-pq-bindings/commit/b33080ea8477e03a77ca764e778a13c908f9e15c))

## [0.6.1](https://github.com/ethereum/lean-pq-bindings/compare/v0.6.0...v0.6.1) (2026-10-26)


### Miscellaneous Chores

* **python:** link the changelog from the PyPI page ([9534b44](https://github.com/ethereum/lean-pq-bindings/commit/9534b447de26e14114a4dc6cb6250adac3a2a634))

## [0.6.0](https://github.com/ethereum/lean-pq-bindings/compare/v0.4.0...v0.6.0) (2026-10-26)


### ⚠ BREAKING CHANGES

* the Claim/slot, Signature, MultiClaimProof, and merge APIs are replaced by leanXMSS/leanSPHINCS secret keys, byte signatures, and Aggregate. The PyPI package is now py-lean-pq.
* replace Python bindings with safe facade ([#10](https://github.com/ethereum/lean-pq-bindings/issues/10))

### Features

* add Java 25 bindings ([#12](https://github.com/ethereum/lean-pq-bindings/issues/12)) ([3690a76](https://github.com/ethereum/lean-pq-bindings/commit/3690a7628c0148f61419c4f3de189880e6f356f7))
* rename to lean-pq and port bindings to upstream leanVM ([c7edcc4](https://github.com/ethereum/lean-pq-bindings/commit/c7edcc46a55d4525c862f6eba89d76c6f4726fcb))
* replace Python bindings with safe facade ([#10](https://github.com/ethereum/lean-pq-bindings/issues/10)) ([4a0f276](https://github.com/ethereum/lean-pq-bindings/commit/4a0f27634d94633a756fac7639a67a4e353df31b))

## [0.4.0](https://github.com/ethereum/py-lean-multisig/compare/v0.3.0...v0.4.0) (2026-05-08)


### Features

* Fix license line formatting in README.md ([#7](https://github.com/ethereum/py-lean-multisig/issues/7)) ([18bbc35](https://github.com/ethereum/py-lean-multisig/commit/18bbc3598a59281a8e966570b01ce935ea9836a3))

## [0.3.0](https://github.com/kevaundray/py-lean-multisig/compare/v0.2.0...v0.3.0) (2026-05-06)


### Features

* use basic binary encoding with signature and public key ([188c183](https://github.com/kevaundray/py-lean-multisig/commit/188c183f45a38c7975fa842f934fd0d26acb68db))

## [0.2.0](https://github.com/kevaundray/py-lean-multisig/compare/v0.0.1...v0.2.0) (2026-05-06)


### Features

* trigger release please ([4896bdf](https://github.com/kevaundray/py-lean-multisig/commit/4896bdf2d5b42b31dcc7197a532676e88dc7c5b5))


### Bug Fixes

* typo ([864ded7](https://github.com/kevaundray/py-lean-multisig/commit/864ded7a7849c753317037619373a4d736a913cb))


### Miscellaneous Chores

* release 0.2.0 ([d0c57d0](https://github.com/kevaundray/py-lean-multisig/commit/d0c57d09c7383d5e252ec3d07b777c54ce903f91))
