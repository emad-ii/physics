#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Check downstream theorems without generating objects in the core replay inventory.
lake build +Cascade:olean +Solution:olean
for file in SourceCheck CascadeBridge ObservationBridge MeasurementBridge; do
  lake env lean -DwarningAsError=true "Extensions/$file.lean"
done
