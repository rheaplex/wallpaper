# Download prebuilt Mathlib (needs network; run once).
cache:
    lake exe cache get

# Build the specification, the proof and the bridge.
prove:
    lake build

# Build the Route A material (separate from the main proof; not imported by it).
routea:
    lake build Submission.RouteA
    printf 'import Submission.RouteA\n#print axioms Submission.WallpaperCatalog.signature_table\n' | lake env lean --stdin
    lake env leanchecker Submission.RouteA.Table

# Regenerate the abelianization certificates checked by Route A.
routea-data:
    cd scripts/abel_cert && python3 emit.py "{{justfile_directory()}}/Submission/RouteA/AbelData.lean"

# Print the axioms the final theorem depends on.
axioms: prove
    printf 'import Solution\n#print axioms there_are_17_wallpaper_groups\n' | lake env lean --stdin

# Independent re-checks. `leanchecker` and the external kernels ship with the
# toolchain, so they are reached through `lake env` / `lake comparator`.
# COMPARATOR_BWRAP points at a launcher that keeps the comparator's sandbox
# working on NixOS; elsewhere it passes straight through to `bwrap`.
audit: prove
    lake env leanchecker --fresh Solution
    COMPARATOR_BWRAP="{{justfile_directory()}}/scripts/comparator-bwrap" lake comparator --paranoid --config config.json
