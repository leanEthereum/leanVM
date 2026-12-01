module

public import X86.Pilot.StackOpenHead118Kit
public import X86.Code.F.Grind_ce796b59

/-!
# `stack_open::open`'s head: the claims' loop's exit, to `grind(13)`'s call (`walk118`)

Walk `StackOpenWalksI.wQx` (RSI = RDX): the `Vec<&StackClaim>`'s header to frame 936 (capacity), 296 (block), 168
(length), the counts to 64, 112, 160; the count's panic (`n + 1 + points ≥ 513`) refuted by `Pre.ck.max`; then the
call: the machine there (`C118`) keeps the config, the claims' `Vec` and the head's frame words.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksI X86.Code.F.Stack_open_open_f2283302

@[expose] public section

/-- `grind`'s label. -/
def grindL : Label := X86.Code.F.Grind_ce796b59.sym

section
variable [XHostV] [AllocModel]

/-- **The machine at `grind(13)`'s call**, from the cut `st`: RSP 8 below the frame, `ps` in RDI and R14, 13 in RSI;
the frame's caller words; only the stack written, the registry kept; the config, the claims' `Vec` and the head's
words in the frame. -/
structure C118 (K : Nat) (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 24
  rdi : reg d .rdi = psP m
  rsi : reg d .rsi = BitVec.ofNat 64 13
  r14 : reg d .r14 = psP m
  cf : CallFrame (mE m) (B m) (svWs m) d
  kp : Kept st.data.dmem d.dmem
  fr : SameOutside st.data.dmem d.dmem (InStk K m)
  lv : ∀ q, live d.dmem q = live st.data.dmem q
  cfg : CfgF m d.dmem
  clv : ClV m d.dmem
  ws : WordsAt d.dmem (B m) (headWs m)
  lw : WordsAt d.dmem (B m) (loopWs m)

theorem rG24 {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {o i : Nat} (ho : o + 8 ≤ 5424)
    (hi : i < 8) : ¬InRange (G m + BitVec.ofNat 64 24) 8 (at' (B m) o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  have e1 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have e2 : (at' (B m) o + BitVec.ofNat 64 i).toNat = (B m).toNat + o + i := by
    simp only [at']
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  rw [inRange_iff (by rw [e1]; omega), e1, e2]
  omega

end

end

end X86.Pilot.StackOpenHead
