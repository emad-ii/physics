#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# These modules now use the package's warningAsError setting.
lake --rehash build +Limits.Comparisons:olean +Limits.CascadeBridge:olean \
  +Limits.ObservationBridge:olean +Limits.MeasurementBridge:olean
