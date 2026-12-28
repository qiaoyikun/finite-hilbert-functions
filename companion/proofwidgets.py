"""Use the pinned ProofWidgets v0.0.62 release with Lake 4.21 --rehash.

Run "python3 companion/proofwidgets.py install" once in a populated checkout.
The generated Lake rule calls "verify" every time it uses the release.
No npm installation, network access or writes to tracked dependencies.
"""
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile

REV = '6980f6ca164de593cb77cd03d8eac549cc444156'
SHA256 = '5141050b2a685dca62f41520ff0ca80f72cbf6d8ecdadb3477a93edaded1167f'
ROOT = Path(__file__).resolve().parents[1] / 'lean'
PKG = ROOT / '.lake/packages/proofwidgets'
CONFIG = PKG / '.lake/checkedRelease.lean'
OVERRIDE = ROOT / '.lake/package-overrides.json'


def require(ok, message):
    if not ok:
        raise SystemExit('ProofWidgets: ' + message)


def git(*args):
    return subprocess.check_output(['git', '-C', str(PKG), *args])


def verify_files():
    """Compare inputs to git objects and installed assets to the local release."""
    require(git('rev-parse', 'HEAD').decode().strip() == REV, 'unexpected revision')
    snapshot = git('archive', '--format=tar', REV, 'widget', 'lakefile.lean')
    with tarfile.open(fileobj=io.BytesIO(snapshot)) as files:
        expected = {m.name: files.extractfile(m).read() for m in files if m.isfile()}
    for name, content in expected.items():
        path = PKG / name
        require(path.is_file() and path.read_bytes() == content, 'changed input ' + name)
    for path in (PKG / 'widget/src').iterdir():
        if path.suffix in {'.js', '.jsx', '.ts', '.tsx'}:
            require(path.relative_to(PKG).as_posix() in expected, 'extra input ' + path.name)
    archive = (PKG / '.lake/ProofWidgets4.tar.gz').read_bytes()
    require(hashlib.sha256(archive).hexdigest() == SHA256, 'unexpected release archive')
    with tarfile.open(fileobj=io.BytesIO(archive), mode='r:gz') as files:
        js = {m.name.removeprefix('./js/'): files.extractfile(m).read() for m in files
              if m.isfile() and m.name.startswith('./js/')}
    folder = PKG / '.lake/build/js'
    require(len(js) == 20 and 'lake.trace' in js, 'incomplete release')
    require({p.name for p in folder.iterdir() if p.suffix == '.js'} == set(js) - {'lake.trace'},
            'wrong JavaScript file set')
    for name, content in js.items():
        require((folder / name).read_bytes() == content, 'changed release file ' + name)


def local_settings():
    """Keep the full manifest entry, changing only the file Lake elaborates."""
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    entry, = [e for e in manifest['packages'] if e['name'] == 'proofwidgets']
    require(entry['rev'] == REV and entry['configFile'] == 'lakefile.lean', 'unexpected pin')
    entry['configFile'] = CONFIG.relative_to(PKG).as_posix()
    override = {'version': manifest['version'], 'packages': [entry]}
    # Keep the pinned module definitions, input enumeration and development target.
    source = (PKG / 'lakefile.lean').read_text()
    i = source.index('/-- Target to update')
    j = source.index('/-- Target to build', i)
    source = source[:i] + '''-- A pinned lockfile is an input. Never write its tracked hash.
target widgetPackageLock pkg : FilePath := do
  inputTextFile (pkg.widgetDir / "package-lock.json")

''' + source[j:]
    anchor = '    let traceFile := pkg.buildDir / "js" / "lake.trace"'
    require(source.count(anchor) == 1, 'unexpected build rule')
    source = source.replace(anchor, '''    -- The production bundle must match the exact local release on every run.
    if !isDev then
      proc { cmd := "python3", args := #["-B", "../../../../companion/proofwidgets.py", "verify"],
             cwd := some pkg.dir } (quiet := true)
      return depInfo
''' + anchor)
    return source, override


def main():
    if sys.argv[1:] not in (['install'], ['verify']):
        raise SystemExit('Usage: python3 companion/proofwidgets.py install|verify')
    verify_files()
    source, override = local_settings()
    settings = [(CONFIG, source), (OVERRIDE, json.dumps(override, indent=2) + '\n')]
    for path, text in settings:
        if path.exists():
            require(path.read_text() == text, 'unexpected local configuration ' + str(path))
        else:
            require(sys.argv[1] == 'install', 'missing configuration ' + str(path))
    for path, text in settings:
        if not path.exists():
            with path.open('x') as output:
                output.write(text)


if __name__ == '__main__':
    main()
