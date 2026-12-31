#!/bin/sh
# Remove a GitHub-hosted runner's preinstalled Rust toolchain, so that what runs next builds with no Rust at all. The
# images ship Rust under ~/.cargo, and macOS images also put rustup's shims in Homebrew's bin.
set -eu

rm -rf "$HOME/.cargo" "$HOME/.rustup"
if [ "$RUNNER_OS" = macOS ]; then
  brew uninstall --ignore-dependencies --force rustup rust 2>/dev/null || true
fi
for tool in cargo rustc rustup; do
  while path=$(command -v "$tool"); do
    echo "removing $path"
    rm -f "$path"
  done
done
