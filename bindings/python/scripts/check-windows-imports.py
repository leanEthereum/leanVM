"""Fail if a Windows wheel's extension module needs the Visual C++ runtime DLLs.

.cargo/config.toml links the C runtime statically (+crt-static) for x86_64-pc-windows-msvc and
aarch64-pc-windows-msvc, so the extension must load on a machine without the Visual C++
redistributable.

Usage: python check-windows-imports.py WHEEL...  (requires `pip install pefile`)
"""

from pathlib import Path
import sys
import zipfile

import pefile

# The dynamic MSVC runtime: the redistributable's DLLs and the UCRT forwarders.
DYNAMIC_CRT_PREFIXES = ("vcruntime", "msvcp", "concrt", "ucrtbase", "api-ms-win-crt-")

# Expected PE machine type per Windows wheel platform tag.
WHEEL_MACHINES = {
    "win_amd64": (pefile.MACHINE_TYPE["IMAGE_FILE_MACHINE_AMD64"], "x86-64"),
    "win_arm64": (pefile.MACHINE_TYPE["IMAGE_FILE_MACHINE_ARM64"], "ARM64"),
}


def main(wheels: list[str]) -> int:
    if not wheels:
        print("usage: check-windows-imports.py WHEEL...", file=sys.stderr)
        return 2
    failed = False
    checked = 0
    for wheel in wheels:
        platform_tag = Path(wheel).stem.rsplit("-", 1)[-1]
        expected = WHEEL_MACHINES.get(platform_tag)
        if expected is None:
            print(f"{wheel}: unsupported Windows wheel platform tag {platform_tag!r}")
            failed = True
            continue
        expected_machine, arch_name = expected
        with zipfile.ZipFile(wheel) as archive:
            wheel_pyds = 0
            for member in archive.namelist():
                if not member.endswith(".pyd"):
                    continue
                checked += 1
                wheel_pyds += 1
                pe = pefile.PE(data=archive.read(member))
                if pe.FILE_HEADER.Machine != expected_machine:
                    print(f"{wheel}:{member}: not an {arch_name} image")
                    failed = True
                dlls = sorted(entry.dll.decode() for entry in pe.DIRECTORY_ENTRY_IMPORT)
                print(f"{wheel}:{member} imports {', '.join(dlls)}")
                dynamic = [dll for dll in dlls if dll.lower().startswith(DYNAMIC_CRT_PREFIXES)]
                if dynamic:
                    print(f"  needs the dynamic C runtime: {', '.join(dynamic)}")
                    failed = True
            if wheel_pyds == 0:
                print(f"{wheel}: no .pyd found")
                failed = True
    if checked == 0:
        print("no .pyd found in the given wheels")
        return 1
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
