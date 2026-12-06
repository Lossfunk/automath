#!/bin/sh
set -eu
cd "$(dirname "$0")"
curl -fsSL --retry 2 https://raw.githubusercontent.com/scipy/dataset-ecg/main/ecg.dat -o ecg.dat
echo 'f20ad3365fb9b7f845d0e5c48b6fe67081377ee466c3a220b7f69f35c8958baf  ecg.dat' | sha256sum -c -
