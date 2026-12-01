module

public import X86.Pilot.AddProdPush
public meta import X86.Code.F.Add_product_c8be44e2
public meta import X86.Sym

/-!
# `constraints::Form::add_product`: the tail jump

From the tail's point: `max` in RSI, `q` in RDX and RCX, the acted-on group's terms' header in RDI, the pops, the jump
to `add_term` (`tail`, its facts `TailAt`). `Mid`: what both paths give of the memory at the jump.
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddProdWalks
  X86.Code.F.Add_product_c8be44e2

@[expose] public section

def termL : Label := "_RNvNtCs6aX68PUoJQI_19stable_lean_vm_core11constraints8add_term"

section
variable [AllocModel]

/-- The machine at `add_term`'s entry: the memory `d0` of the tail's point, `add_term`'s arguments, the entry's RSP,
callee-saved registers and DF. -/
structure TailAt (m : MachineData) (d0 : DataMem) (d1 : MachineData) : Prop where
  dmem : d1.dmem = d0
  rdi : reg d1 .rdi = linV d0 m
  rsi : reg d1 .rsi = mxOf m
  rdx : reg d1 .rdx = loOf m
  rcx : reg d1 .rcx = hiOf m
  rsp : rspOf d1 = rspOf m
  cs : ∀ q, calleeSaved q = true → reg d1 q = reg m q
  df : d1.df = m.df
  ret : word d0 (rspOf m) = word m.dmem (rspOf m)

/-- What both paths give of the memory at the jump: the groups with the acted-on one at `gOf`, its terms a vector
whose words are the entry's (none for a new group), the blocks' places, what was written. -/
structure Mid (m : MachineData) (d0 : DataMem) : Prop where
  vec : VecAt d0 (gv m) 32
  len : lenAt d0 (gv m) = (if gOf m < lenM m then lenM m else lenM m + 1)
  keep : ∀ t < lenM m, elem d0 (ptrAt d0 (gv m)) 4 t = elem m.dmem (ptrM m) 4 t
  key : word d0 (slotAt d0 m (gOf m)) = mnOf m
  lvec : VecAt d0 (linV d0 m) 24
  lxs : elems d0 (ptrAt d0 (linV d0 m)) 3 (lenAt d0 (linV d0 m)) = linXs m
  lblk : blkAt d0 (linV d0 m) 24 = linBlk0 m
  lptr : linBlk0 m ≠ 0 → ptrAt d0 (linV d0 m) = linP0 m
  bW : Apart (ptrAt d0 (gv m)) (capAt d0 (gv m) * 32) (W 296 m) (stack + 304)
  lbW : capAt d0 (linV d0 m) ≠ 0 →
    Apart (ptrAt d0 (linV d0 m)) (capAt d0 (linV d0 m) * 24) (W 296 m) (stack + 304)
  lbB : capAt d0 (linV d0 m) ≠ 0 →
    Apart (ptrAt d0 (linV d0 m)) (capAt d0 (linV d0 m) * 24) (ptrAt d0 (gv m)) (capAt d0 (gv m) * 32)
  lbV : capAt d0 (linV d0 m) ≠ 0 → Apart (ptrAt d0 (linV d0 m)) (capAt d0 (linV d0 m) * 24) (gv m) 24
  lfit : lenAt d0 (linV d0 m) = capAt d0 (linV d0 m) → ncap 24 (capAt d0 (linV d0 m)) * 24 ≤ 2 ^ 63 - 8
  old : Old m (ptrAt d0 (gv m)) (capAt d0 (gv m) * 32)
  live : ∀ q, q ≠ ptrM m → q ≠ ptrAt d0 (gv m) → live d0 q = live m.dmem q
  ko : KeptOut m.dmem d0 (InRange (ptrM m) (blkM m))
  fr : SameOutside m.dmem d0 (fun q => InRange (gv m) 24 q ∨ InRange (ptrM m) (blkM m) q ∨
    InRange (ptrAt d0 (gv m)) (capAt d0 (gv m) * 32) q ∨ InRange base size q ∨ InRange (W 296 m) (stack + 296) q)
  wM : Mapped d0 (W 296 m) (stack + 304)

omit [AllocModel] in
theorem lin_eval (p : BitVec 64) (g : Nat) (h : 32 * g < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 p
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 g) (BitVec.ofNat 64 5))) =
      p + BitVec.ofNat 64 (32 * g) + BitVec.ofNat 64 8 := by
  rw [shl5 (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm]

variable [XHostV]

omit [AllocModel] [XHostV] in
theorem B80 (m : MachineData) : B m + BitVec.ofNat 64 80 = rspOf m := by
  unfold B; exact r_add 80 m

/-- **The tail**: from the tail's point, the jump to `add_term` with its arguments. -/
theorem tail {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 52)) (hT : Tj m st) (hg : gOf m ≤ lenM m) :
    Eventually (stepX) (fun st' => st'.pc = Labels.label termL ∧ TailAt m st.data.dmem st'.data) st := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  have hlen := len32 hpre
  have hBm : Mapped st.data.dmem (B m) 88 := by
    rcases hT.mem with ⟨-, -, h⟩ | ⟨-, -, -, -, -, -, -, h, -⟩
    · exact hBm0.of_kept h
    · exact AddTerm.keepM h hBm0 (oldB hpre)
  have hrsp := hT.rsp
  let E := Env.ofMachine st.data [(B m, 88)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SJ st.data := by match_auto using [SJ] [hrsp]
  ok_split wJ_ok with hcx hdx hsi hdi hsp hpop hmem hr
  refine walk_then hp wJ hwf (by walk_ret) hpc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hd : d1.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hw : ∀ o v, (o, v) ∈ ws m → word st.data.dmem (B m + BitVec.ofNat 64 o) = v := fun _ _ h => hT.words _ h
  refine .done _ ⟨rfl, hd, ?_, ?_, (reg_of hm1 hdx).trans hT.rcx, (reg_of hm1 hcx).trans hT.r8,
    (reg_of hm1 hsp).trans ((eval_ptr rfl 80).trans (B80 m)), ?_, hm1.df.trans hT.df, ?_⟩
  · refine (reg_of hm1 hdi).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (reg st.data .rax)
      (BinOp.apply .shl .W64 (reg st.data .rbx) (BitVec.ofNat 64 5))) = _
    rw [hT.rax, hT.rbx, lin_eval _ _ (by omega)]
    rfl
  · refine (reg_of hm1 hsi).trans ((mx_eval _).trans ?_)
    show (if (reg st.data .r14).toNat < (reg st.data .r12).toNat then reg st.data .r12 else reg st.data .r14) = _
    rw [hT.r12, hT.r14]
    rfl
  · refine exit_saved (d := st.data) (R := [(B m, 88)]) (b := B m) (sz := 88) hm1 (r := 0) rfl hBm hpop
      (fun p hp => ?_) (fun q hq hn => ?_)
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hw _ _ (by simp [ws])⟩
      · exact ⟨by decide, hw _ _ (by simp [ws])⟩
      · exact ⟨by decide, hw _ _ (by simp [ws])⟩
      · exact ⟨by decide, hw _ _ (by simp [ws])⟩
      · exact ⟨by decide, hw _ _ (by simp [ws])⟩
      · exact ⟨by decide, hw _ _ (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn
  · have := hw 80 (word m.dmem (rspOf m)) (by simp [ws])
    rwa [B80] at this

end

end

end X86.Pilot.AddProd
