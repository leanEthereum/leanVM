#!/bin/sh
# Install Ubuntu packages on a GitHub-hosted runner: `apt-install.sh [apt-get install option]... <package>...`.
# Some runners start without their Ubuntu sources, so `apt-get update` reads only packages.microsoft.com and every
# Ubuntu package has no installation candidate. Such a runner gets Ubuntu's archive for its own release.
set -eu

sudo apt-get update
if ! apt-get indextargets --format '$(ORIGIN)' | grep -qx Ubuntu; then
  . /etc/os-release
  case "$(dpkg --print-architecture)" in
    amd64 | i386) uri=http://archive.ubuntu.com/ubuntu ;;
    *) uri=http://ports.ubuntu.com/ubuntu-ports ;;
  esac
  echo "apt read no Ubuntu index: adding $uri for $VERSION_CODENAME"
  printf 'Types: deb\nURIs: %s\nSuites: %s %s-updates %s-security\nComponents: main universe restricted multiverse\nSigned-By: /usr/share/keyrings/ubuntu-archive-keyring.gpg\n' \
    "$uri" "$VERSION_CODENAME" "$VERSION_CODENAME" "$VERSION_CODENAME" |
    sudo tee /etc/apt/sources.list.d/ubuntu-fallback.sources >/dev/null
  sudo apt-get update
fi
sudo apt-get install -y "$@"
