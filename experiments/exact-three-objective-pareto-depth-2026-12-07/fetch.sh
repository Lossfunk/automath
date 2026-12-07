#!/bin/sh
set -eu
cd "$(dirname "$0")"
rev=$(cat moocore-revision.txt)
curl -fsSL --retry 2 https://www.fueleconomy.gov/feg/epadata/vehicles.csv.zip -o vehicles.csv.zip
curl -fsSL --retry 2 'https://huggingface.co/datasets/open-llm-leaderboard/contents/resolve/refs%2Fconvert%2Fparquet/default/train/0000.parquet?download=true' -o leaderboard.parquet
curl -fsSL --retry 2 https://repo.maven.apache.org/maven2/com/github/mbuzdalov/non-dominated-sorting-implementations/0.2.1/non-dominated-sorting-implementations-0.2.1.jar -o jfb.jar
curl -fsSL --retry 2 "https://codeload.github.com/multi-objective/moocore/tar.gz/$rev" -o moocore-src.tgz
sha256sum -c checksums.txt
