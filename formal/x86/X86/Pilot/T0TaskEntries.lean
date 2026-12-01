module

public import X86.Pilot.PoolEndEnv
public import X86.Code.F.New_call_02b4ebba
public import X86.Code.F.New_call_08289a04
public import X86.Code.F.New_call_10801be7
public import X86.Code.F.New_call_256db43a
public import X86.Code.F.New_call_260288c3
public import X86.Code.F.New_call_28e09140
public import X86.Code.F.New_call_2d27f094
public import X86.Code.F.New_call_2f8a699f
public import X86.Code.F.New_call_32d0c18a
public import X86.Code.F.New_call_390ccfe5
public import X86.Code.F.New_call_48a0ed0b
public import X86.Code.F.New_call_4da59e2b
public import X86.Code.F.New_call_50580ca7
public import X86.Code.F.New_call_5cc2dc65
public import X86.Code.F.New_call_69122d05
public import X86.Code.F.New_call_6d209e4f
public import X86.Code.F.New_call_77bcc9ac
public import X86.Code.F.New_call_7e7516b8
public import X86.Code.F.New_call_8b9d0ddb
public import X86.Code.F.New_call_8c44fde2
public import X86.Code.F.New_call_95ffed1d
public import X86.Code.F.New_call_9b5348ec
public import X86.Code.F.New_call_9c1f59df
public import X86.Code.F.New_call_9e4341ad
public import X86.Code.F.New_call_a0181791
public import X86.Code.F.New_call_abe710e4
public import X86.Code.F.New_call_b312df2e
public import X86.Code.F.New_call_b9e235f4
public import X86.Code.F.New_call_bc1a32db
public import X86.Code.F.New_call_ccde8afd
public import X86.Code.F.New_call_d2ffa4e2
public import X86.Code.F.New_call_d408634f
public import X86.Code.F.New_call_de135192
public import X86.Code.F.New_call_def13893
public import X86.Code.F.New_call_e2812849
public import X86.Code.F.New_call_f0940e8a
public import X86.Code.F.New_call_f142c997
public import X86.Code.F.New_call_f5c4ae36
public import X86.Code.F.New_call_fc11af1c

/-!
# Every pool task function's entry is a task's (`PoolEnd.TaskEntry`)

One theorem per `New_call_*` function of the binary (the task functions the pool's `dispatch` calls).
-/

namespace X86.Pilot.T0TaskEntries

open X86 X86.Pilot.PoolEnd

@[expose] public section

variable [XHostV]

theorem taskEntry_02b4ebba (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_02b4ebba.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_02b4ebba.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_08289a04 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_08289a04.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_08289a04.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_10801be7 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_10801be7.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_10801be7.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_256db43a (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_256db43a.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_256db43a.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_260288c3 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_260288c3.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_260288c3.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_28e09140 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_28e09140.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_28e09140.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_2d27f094 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_2d27f094.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_2d27f094.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_2f8a699f (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_2f8a699f.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_2f8a699f.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_32d0c18a (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_32d0c18a.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_32d0c18a.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_390ccfe5 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_390ccfe5.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_390ccfe5.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_48a0ed0b (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_48a0ed0b.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_48a0ed0b.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_4da59e2b (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_4da59e2b.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_4da59e2b.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_50580ca7 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_50580ca7.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_50580ca7.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_5cc2dc65 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_5cc2dc65.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_5cc2dc65.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_69122d05 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_69122d05.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_69122d05.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_6d209e4f (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_6d209e4f.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_6d209e4f.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_77bcc9ac (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_77bcc9ac.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_77bcc9ac.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_7e7516b8 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_7e7516b8.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_7e7516b8.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_8b9d0ddb (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_8b9d0ddb.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_8b9d0ddb.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_8c44fde2 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_8c44fde2.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_8c44fde2.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_95ffed1d (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_95ffed1d.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_95ffed1d.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_9b5348ec (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_9b5348ec.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_9b5348ec.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_9c1f59df (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_9c1f59df.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_9c1f59df.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_9e4341ad (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_9e4341ad.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_9e4341ad.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_a0181791 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_a0181791.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_a0181791.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_abe710e4 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_abe710e4.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_abe710e4.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_b312df2e (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_b312df2e.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_b312df2e.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_b9e235f4 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_b9e235f4.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_b9e235f4.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_bc1a32db (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_bc1a32db.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_bc1a32db.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_ccde8afd (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_ccde8afd.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_ccde8afd.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_d2ffa4e2 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_d2ffa4e2.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_d2ffa4e2.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_d408634f (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_d408634f.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_d408634f.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_de135192 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_de135192.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_de135192.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_def13893 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_def13893.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_def13893.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_e2812849 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_e2812849.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_e2812849.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_f0940e8a (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_f0940e8a.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_f0940e8a.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_f142c997 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_f142c997.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_f142c997.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_f5c4ae36 (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_f5c4ae36.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_f5c4ae36.placed h, rfl, rfl, by decide, by decide⟩

theorem taskEntry_fc11af1c (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_fc11af1c.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_fc11af1c.placed h, rfl, rfl, by decide, by decide⟩

end

end X86.Pilot.T0TaskEntries
