# Reproduce the archival GSM-Plus illustration

Python 3 standard library only. First run the 80 exact synthetic checks:

    python3 replay.py --self-test

Download the three unchanged source files from the author's pinned commit:

    mkdir -p gsmplus-source
    root=https://raw.githubusercontent.com/qtli/GSM-Plus/c4c8e3e9ec2cf2f24b54e0021608e6be73df07b7
    curl -fL "$root/dataset/gsmplus_test.json" -o gsmplus-source/dataset_run_snapshot.json
    curl -fL "$root/results/metamath_13b.json" -o gsmplus-source/results_metamath_13b.json
    curl -fL "$root/results/metamath_70b.json" -o gsmplus-source/results_metamath_70b.json
    python3 replay_gsmplus.py gsmplus-source | diff - gsmplus-replay.txt

The script verifies each Git blob hash. The primary row requires identical archived prompts
and perturbation type and identical reference answer across both archive files and the
benchmark snapshot. It uses the archives' Boolean verdicts, not a new evaluation.
Tasks are equally weighted, and each task's variants are equally weighted. For independent
scenarios, the two variants are sampled independently with replacement. Model A is 70B
and B is 13B. Other rows are sensitivity checks with different inclusion rules.
