#!/usr/bin/env python3
"""Review, update or rebuild the SHA-256 manifest of the package (MANIFEST_SHA256.json).

  python3 scripts/update_manifest.py            report changed and unlisted files; exit status 1 if any
  python3 scripts/update_manifest.py --write    record the current hashes of the listed files
  python3 scripts/update_manifest.py --init     rebuild the list from the files present and write it

The manifest lists every file of the package except itself, hidden files, version-control
data, build products and caches. `reproduce.py` checks it before any computation.

Without an option the script changes nothing. It exits with status 1 when a listed file has
changed or a package file is unlisted, so that it can serve as a completeness check.
"""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'MANIFEST_SHA256.json'
EXCLUDED_DIRECTORIES = {'.git', 'build', '__pycache__', '.lake', '.venv', 'sim1_out', 'sim2_out'}
EXCLUDED_NAMES = {MANIFEST, '.DS_Store'}


def package_files():
    files = []
    for path in sorted(ROOT.rglob('*')):
        relative = path.relative_to(ROOT)
        if not path.is_file() or path.is_symlink():
            continue
        if any(part in EXCLUDED_DIRECTORIES for part in relative.parts) or path.name in EXCLUDED_NAMES:
            continue
        if any(part.startswith('.') for part in relative.parts):
            continue    # hidden files (.gitignore, .github/) are configuration, and some upload routes drop them
        files.append(relative.as_posix())
    return files


def digest(name):
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--write', action='store_true', help='Write the current hashes of the listed files')
    parser.add_argument('--init', action='store_true', help='Rebuild the file list from the package and write it')
    args = parser.parse_args()
    path = ROOT / MANIFEST
    if args.init:
        manifest = dict(algorithm='sha256', files={name: digest(name) for name in package_files()})
        path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
        print(json.dumps({'files_listed': len(manifest['files']), 'written': MANIFEST}, indent=2))
        return 0
    manifest = json.loads(path.read_text(encoding='utf-8'))
    changes = []
    for name, old in manifest['files'].items():
        file = (ROOT / name).resolve()
        if ROOT not in file.parents or not file.is_file():
            raise SystemExit('Missing or invalid manifest path: ' + name)
        new = digest(name)
        if old != new:
            changes.append(name)
        manifest['files'][name] = new
    unlisted = sorted(set(package_files()) - set(manifest['files']))
    print(json.dumps({'changed_files': changes, 'files_not_listed': unlisted, 'write_requested': args.write}, indent=2))
    if args.write:
        path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
        print('Updated the hashes of the listed files. PROVENANCE.json is left as it is.')
        return 0
    return 1 if changes or unlisted else 0


if __name__ == '__main__':
    raise SystemExit(main())
