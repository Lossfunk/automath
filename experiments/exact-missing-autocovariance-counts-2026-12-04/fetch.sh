#!/usr/bin/env bash
set -euo pipefail
curl -fLsS 'https://archive.ics.uci.edu/static/public/235/individual+household+electric+power+consumption.zip' -o power.zip
curl -fLsS 'https://archive.ics.uci.edu/static/public/501/beijing+multi+site+air+quality+data.zip' -o air.zip
sha256sum -c data.sha256
unzip -p air.zip PRSA2017_Data_20130301-20170228.zip >air-inner.zip
