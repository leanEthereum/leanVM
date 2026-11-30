module

public import X86.Pilot.StackOpenSpec
public import X86.Pilot.WdcLvKit

/-!
# `stack_open::open`'s head: its cuts, one step per call, and `HeadOk` from the steps

The head (directives 0 to 281) by its calls: `derive_config` (back at 26, the config at frame 1264), `__rust_alloc`
for the `Vec<&StackClaim>` (back at 47, the config moved to frame 952/880/960, 944/280/288, 968/976), the collect and
the assertions' loops (56, 95, 118) ending in `grind(13)` (back at 142), the sixteen `sample`s (loop head 143, the
challenges at frame `1264 + 16 i`), their `memcpy` to frame 304 (back at 155), then `coordinate_weights` (loops 159,
179, 195, 209; `field::mul`, `try_map(reduce)`; the 128 images copied to frame 3320, cut 281). Each cut keeps
`StackOpenCuts.Body` and the rest of the model's program (`Cont`); the transcript moves are the grind (step 47) and the
samples (step 143).

`headOk`: the head from its steps `H0` to `H155`, the samples by `loop_up`.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec

@[expose] public section

section
variable [XHost] [AllocModel]

/-! ## Values in the frame -/

/-- **`WhirConfig` in memory** (`derive_config`'s `Ok`, `WdcModel.Post`), each word at its address: `log_inv_rates`'
capacity, pointer and length (`rateAt`), `folds`' (`foldAt`), `queries`' slice (the table's entry); both blocks fresh
since the entry `m`. -/
structure CfgAt (m : MachineData) (d : DataMem) (rc rp rl fc fp fl qp ql : BitVec 64) : Prop where
  rLen : word d rl = BitVec.ofNat 64 (WdcModel.rounds (logN m) + 1)
  rCap : WdcModel.rounds (logN m) + 1 ≤ (word d rc).toNat
  rBlk : WdcModel.Blk m d (word d rp) (word d rc).toNat
  rVal : ∀ i < WdcModel.rounds (logN m) + 1,
    word d (at' (word d rp) (8 * i)) = BitVec.ofNat 64 (WdcModel.rateAt (rateOf m) i)
  fLen : word d fl = BitVec.ofNat 64 (WdcModel.rounds (logN m) + 1)
  fCap : WdcModel.rounds (logN m) + 1 ≤ (word d fc).toNat
  fBlk : WdcModel.Blk m d (word d fp) (word d fc).toNat
  fVal : ∀ i < WdcModel.rounds (logN m) + 1, word d (at' (word d fp) (8 * i)) = BitVec.ofNat 64 (WdcModel.foldAt i)
  qPtr : word d qp = qPtr m.dmem (logN m) (rateOf m)
  qLen : word d ql = word m.dmem (at' (qEnt (logN m) (rateOf m)) 8)

/-- The config as `derive_config` writes it, `out` at frame 1264. -/
abbrev Cfg26 (m : MachineData) (d : DataMem) : Prop :=
  CfgAt m d (at' (B m) 1264) (at' (B m) 1272) (at' (B m) 1280) (at' (B m) 1288) (at' (B m) 1296) (at' (B m) 1304)
    (at' (B m) 1312) (at' (B m) 1320)

/-- The config where the body keeps it from directive 47 on. -/
abbrev CfgF (m : MachineData) (d : DataMem) : Prop :=
  CfgAt m d (at' (B m) 952) (at' (B m) 880) (at' (B m) 960) (at' (B m) 944) (at' (B m) 280) (at' (B m) 288)
    (at' (B m) 968) (at' (B m) 976)

/-- The entry's values the head keeps in the frame: `log_n` (88), `ps` (104), `&stack` (152), `&committed` (272), the
OOD claim's four words (1056 to 1080). -/
def headWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(88, word m.dmem (at' (comP m) 96)), (104, psP m), (152, stkV m), (272, comP m),
    (1056, word m.dmem (at' (comP m) 64)), (1064, word m.dmem (at' (comP m) 72)),
    (1072, word m.dmem (at' (comP m) 80)), (1080, word m.dmem (at' (comP m) 88))]

/-! ## The rest of the program -/

/-- From the samples on, `cs` drawn and `n` to go: the rest of the sixteen, then `restBasis` on their map. -/
def restSamples (C : Callees) (m : MachineData) (cs : List V) (n : Nat) : Mv Unit :=
  (Mv.sampleN n).bind fun xs => restBasis C (cfgOf m) (oracleAt m.dmem (comP m)) (logN m) (stackOf m) (claimsOf m)
    (ringOf m) (coordWeights (cs ++ xs))

omit [AllocModel] in
theorem whole_eq_samples (C : Callees) (m : MachineData) :
    whole C m = (Mv.grindE 13).bind fun _ => restSamples C m [] 16 := rfl

/-! ## The cuts -/

/-- **Cut 26**, back from `derive_config`: its `Ok` at frame 1264 (R12), the claims' pointer and count in R15 and
R14, `&ring` in RBX, the entry's values in the frame; nothing of the transcript run. -/
structure At26 (C : Callees) (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 26)
  bd : Body K m st
  cfg : Cfg26 m st.data.dmem
  r12 : reg st.data .r12 = at' (B m) 1264
  r14 : reg st.data .r14 = reg m .r8
  r15 : reg st.data .r15 = reg m .rcx
  rbx : reg st.data .rbx = reg m .r9
  ws : WordsAt st.data.dmem (B m) (headWs m)
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (whole C m) (psOf st.data.dmem (psP m))

/-- **Cut 47**, back from `__rust_alloc(8 n + 8, 8)` (`n` the point claims): the block at RAX, fresh since the entry;
the config in the frame (`CfgF`). -/
structure At47 (C : Callees) (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 47)
  bd : Body K m st
  cfg : CfgF m st.data.dmem
  blk : WdcModel.Blk m st.data.dmem (reg st.data .rax) (clN m + 1)
  r12 : reg st.data .r12 = at' (B m) 1264
  r14 : reg st.data .r14 = reg m .r8
  r15 : reg st.data .r15 = reg m .rcx
  rbx : reg st.data .rbx = reg m .r9
  ws : WordsAt st.data.dmem (B m) (headWs m)
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (whole C m) (psOf st.data.dmem (psP m))

/-- **Cut 142**, back from `grind(13)`: the assertions passed, the `Vec<&StackClaim>` built (pointer at frame 1088 +
its words), R14 `ps`; the grind run. -/
structure At142 (C : Callees) (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 142)
  bd : Body K m st
  cfg : CfgF m st.data.dmem
  r14 : reg st.data .r14 = psP m
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (restSamples C m [] 16) (psOf st.data.dmem (psP m))

/-- **Cut 143**, the samples' loop head, `i < 16` drawn: RBX `16 i`, R14 `ps`, the challenges at frame `1264 + 16 j`. -/
structure At143 (C : Callees) (K k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 143)
  bd : Body K m st
  cfg : CfgF m st.data.dmem
  lt : i < 16
  rbx : reg st.data .rbx = BitVec.ofNat 64 (16 * i)
  r14 : reg st.data .r14 = psP m
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (restSamples C m (esAt st.data.dmem (at' (B m) 1264) i) (16 - i))
    (psOf st.data.dmem (psP m))

/-- **Cut 155**, back from the challenges' `memcpy` to frame 304. -/
structure At155 (C : Callees) (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 155)
  bd : Body K m st
  cfg : CfgF m st.data.dmem
  cont : Cont (whole C m) (psOf m.dmem (psP m))
    (restBasis C (cfgOf m) (oracleAt m.dmem (comP m)) (logN m) (stackOf m) (claimsOf m) (ringOf m)
      (coordWeights (esAt st.data.dmem (at' (B m) 304) 16)))
    (psOf st.data.dmem (psP m))

/-! ## The steps -/

/-- **The entry to `derive_config`'s return.** -/
def H0 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → Eventually stepX (At26 C K k m) ⟨m, Host.addrOf k⟩

/-- **The claims' `Vec` allocated.** -/
def H26 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ st, At26 C K k m st → Eventually stepX (At47 C K k m) st

/-- **The collect, the assertions, the grind.** -/
def H47 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ st, At47 C K k m st → Eventually stepX (At142 C K k m) st

/-- **To the samples' loop.** -/
def H142 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ st, At142 C K k m st → Eventually stepX (At143 C K k m 0) st

/-- **A sample**: the next turn, or after the sixteenth the challenges' copy. -/
def H143 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ i st, At143 C K k m i st →
    Eventually stepX (fun st' => At143 C K k m (i + 1) st' ∨ At155 C K k m st') st

/-- **`coordinate_weights`** and the images' copy, to cut 281. -/
def H155 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ st, At155 C K k m st → Eventually stepX (fun st' => ∃ phi, At281 C K k m phi st') st

/-- **The head from its steps.** -/
theorem headOk {C : Callees} {K k : Nat} (h0 : H0 C K k) (h26 : H26 C K k) (h47 : H47 C K k) (h142 : H142 C K k)
    (h143 : H143 C K k) (h155 : H155 C K k) : HeadOk C K k := by
  intro m hpre
  have hs := loop_up (I := fun i st => At143 C K k m i st) (Q := At155 C K k m) (N := 16) (fun _ _ h => h.lt)
    (fun i st h => h143 m hpre i st h)
  refine Eventually.bind (h0 m hpre) fun st1 a26 => ?_
  refine Eventually.bind (h26 m hpre st1 a26) fun st2 a47 => ?_
  refine Eventually.bind (h47 m hpre st2 a47) fun st3 a142 => ?_
  refine Eventually.bind (h142 m hpre st3 a142) fun st4 a143 => ?_
  exact Eventually.bind (hs 0 st4 a143) fun st5 a155 => h155 m hpre st5 a155

end

end

end X86.Pilot.StackOpenHead
