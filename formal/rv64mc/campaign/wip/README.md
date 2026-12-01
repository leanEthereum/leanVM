# Unfinished proof files

Each file here is a proof module that was being written when the campaign stopped. They sit outside `Rv64mc/` so that the library's build (which builds every file under `Rv64mc/`) ignores them. To resume one, copy it to the same path under `formal/rv64mc/` in your worktree, finish it, and commit it there; delete it here in the same commit.

There are none at present. (`Sponge::new`'s functional total contract, `SpongeNewF.lean`, was superseded by its windows-free partial contract, `Rv64mc/Proof/Transcript/SpongeNewP.lean`, which is what `Transcript::new`'s proof takes.)
