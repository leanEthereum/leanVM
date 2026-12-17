# Checking only the native transcript prefix

**Candidate for review.** The [two-trial proof](twice.md) uses private tests on the native permutation transitions of whole commitment trees. Here is a way to drop those tests in the implementation. It uses the concrete format of the native hash inputs. The randomness in this argument is solely that of the **ideal native permutation** and the independent private coins. It says nothing about the rounds of a guest instruction.

## Check

Read the ordinary successful proof with the existing verifier. Keep the nonce bound and all the public tests. From the native duplex step on the IV and public input through the last of the ten draws giving the first 57 queries, require all **output** suffixes of length 512 bits to be distinct and nonzero. Include each step caused by a fifth waiting scalar. Count the successful nonce step once, as the first query draw. Exclude the alternatives that failed. The [reader](prototype/src/tape.rs) stores only these suffixes. Failed alternatives are tried from the same parent with different nonce values. We can use the logical transcript stopping at the smallest successful nonce even if the prover evaluates additional candidates in parallel.

Call the sampler with the full tests strict. Every strict success passes this check. Indeed a first repeated input on the main path would require a repeated preceding suffix or a zero one. Failed alternatives have different nonces and do not advance the main path. The suffix checks of the strict rule therefore imply the result by induction. For the fast path the extra check fits inside the native collision allowance by coupling until the first such repeat. The following proof concerns the low path, where an additive collision allowance per attempt by itself would be too large.

Use the same private coins in both samplers. Sample them even for attempts never reached. Write `b` for the probability in **one** attempt of passing the new rule and failing the strict one. The probability that the outputs differ by the cap is at most `2^480 b`, regardless of dependence through the common permutation. Keep the same observer oracle in this coupling. We bound `b` next.

## Ten fresh draws

If all ten window inputs are fresh relative to the trial, take out the factor `r=(7/2048)^57` by [forcing the windows](twice.md#distinct-draws-at-the-first-query). This calculation can stop a record at the first old such input. A strict failure still requires one of the stops in the independent comparison. The comparison charges the first such stop even if it occurs before a forced draw. To see why this is enough, use the forced process on the whole record up to an old input or rejection. The mass of any completed fresh success in the original random function experiment is exactly `r` times its forced mass. In the forced process the comparison need only be valid through the first stop. For forward histories the density correction from function to permutation is at most two. Thus `2 r clean` suffices, using the deliberately larger `clean` of [the numerical check](twice.py). Only the one-trial collision, separation and mark charges are needed here.

## Which earlier inputs can occur?

Consider eleven targets. The first is the last of 24 separate draws for the first WHIR out-of-domain point. The others are the ten window inputs. Under the new check their input suffixes of length 512 are nonzero and pairwise distinct. None is a previous main step or a failed alternative at a different parent. At the same parent a failed alternative has a different nonce. The only other possible old inputs are noninitial blocks of padded hashes computed **before** the first target. There are no new padded hashes between targets. A two-digest hash uses one block and so cannot occur. This leaves the bytecode IV, leaves of the first tree and leaves of the second tree.

The duplex overwrites the first 1024 bits, preserving the final 576. Ten targets have zero in the overwritten bits. For the nonce the overwritten part is the observed out-of-domain value, its fixed tag, the nonce, its fixed tag and zeros. This leaves at most `192+25` free bits and fixes `807`. These are two fixed patterns, with no need to guess the value. In a padded hash a noninitial block adds a known block to the preceding output by XOR. Once we fix its message, the pattern therefore prescribes 1024 or 807 bits of that preceding output.

The bytecode and first leaves are fixed given the private coins, independently of the native permutation. There are fewer than `2^31` blocks, counting four blocks per first leaf. Evaluate these messages alone on the permutation. Union over block positions, the two patterns and fresh reply numbers in this evaluation, allowing a factor two for sampling without replacement. The probability of any match is at most `2^65·2^-807`. This argument permits repeated blocks, since every reply is first obtained at some fresh step.

## Two old targets from the second tree

The second tree has `2^27` leaves of three blocks each. Its leaf messages depend on the execution and six first fold challenges in `E`. At fixed execution there are at most `2^1152` choices of the latter. This enumeration removes all dependence of the messages on the permutation, even if the actual challenges depend on prior hashes.

For any two old targets in these leaves at least one has the zero pattern. Choose the two noninitial block positions in order. The preceding output suffixes of length 512 must be distinct by the new check, since the hash block addition preserves these bits. For fixed messages we can evaluate just the two leaf prefixes on the same random permutation. There are at most four first occurrences of replies. Union over two distinct such reply numbers, and use the two prescribed patterns. A factor eight covers the choices of which patterns and sampling without replacement. The bound is

`2^(1152 + 2·28 + 4 + 3 − 1024 − 807) = 2^-616.`

We did not condition on the prefixes actually being used. A target equal to an input on the actual execution is still equal to that input in this separate evaluation of the same message on the same permutation.

## Just one old window

We may now suppose that the old window is the only old target, since cases with two or more, including an old last point draw, were covered. Let `D` say that some noninitial hash input before the first target has one of the two rate patterns. At this time `D` is decided. Its probability is less than `2^-140`. Indeed apply the ordinary one-trial coupling to independent duplex draws only up to this time, with no query restrictions. This costs at most `clean`. In the comparison the six fold draws are independent of the padded hash table. Fix them and the execution and apply the first-leaf calculation to **all** the leaf and bytecode messages, still fewer than `2^31` blocks. This costs at most `2^65·2^-807`. The estimate for `D` is unconditional.

The immediately preceding main output must be fresh. For the nonce this is the final point draw. For the next draw it is the successful nonce reply. For any later draw it is the preceding window reply. The final 576 bits of this fresh reply must match those of a known hash input. Allow all `2^25` nonce attempts in the estimate, without requiring any particular win. There are fewer than `2^26` possible fresh steps and fewer than `2^33` earlier hash inputs to try. Conditional on the past at each such step, including `D`, the chance per target is at most `2^-575` by deferred sampling. Thus the remaining case costs at most

`Pr[D]·2^(26 + 33 − 575).`

## Total

The [rational calculation](light.py) adds the preceding four bounds, multiplies by the cap and adds the selection bound from the two-trial argument. This gives less than `2^-132` for selection on this path and still leaves the total below `2^-130` in the [finite experiment](routes.md#statement). The argument does not bound the average running time of this path. It replaces the extra logging of native queries on a trial that reaches the decision.

## Finite implementation

On the passing public shape the prefix calculation stores 1024 entries including the zero sentinel. There are 33 duplex steps through the global point, 17 through the bus weights, 269 for the bus, five for bytecode, one constraint weight, 22 table rounds, 51 steps for the 204 table entries, eight for the batch and segment, 43 per permutation layer for twelve layers, 29 for the opening, 32 for the slices and ring weights through batching, six lane folds and 24 point draws. This gives 1013 through the last point draw. The ten first query draws finish the check. The bound for all logical native transitions still counts ≤`2^25` trials per grind.

The [private build](prototype/bounded.py) compiles a generated copy of the prover's nonce search with a limit. Each call is for 17 bits and a whole number of search windows fits the limit. If the search fails, use the out-of-range value `2^25` as a sentinel while finishing the candidate. The [driver](prototype/src/retain.rs) drops a grinding error. If the sentinel happens to pass the verifier's work check, the prefix reader still rejects the candidate by checking the six nonce values. The sentinel is never published. Continuing a doomed computation on a fixed permutation cannot affect any future attempt. The proof above counts only the logical prefix through exhaustion. The physical attempt with a sentinel can make extra private calls. The existing verifier is unchanged.

The synthetic selector takes at most 256 raw indices per list. Before 57 have been accepted the probability of a rejected raw index given the history is at most `2^-11+56·2^-24<2^-10`. A shortfall needs at least 200 rejections, costing at most `2^256·2^-2000` per list. The union costs `2^-1734`. Choose the low path on this event. It only lowers the chance of a wrong fast choice, and contributes at most `2^-1254` to mean attempts. In the ideal random byte stream the unread bytes after the selector remain independent and uniform. The benchmark uses a host random device. Its output law is not certified as independent uniform randomness.
