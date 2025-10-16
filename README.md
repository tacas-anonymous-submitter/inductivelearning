# LICE learner

## Files of interest

* `src/lice_sat.py`  main algorithm from the paper
* `src/run.py` main CLI to run single experiments
* `src/run_benchmarks.sh` run all experiments

## Getting started

```
python -m venv .
. bin/activate
pip install -r src/requirements.txt # Or python -m pip install r src/requirements.txt
```

Usage:
```
usage: run.py [-h] [-t {tr,sep,python}] [-v] [-a] [-r | --rs | --no-rs] [--shorten | --no-shorten] [--strict | --no-strict] [--sanity] fname

positional arguments:
  fname                 model file name to load

options:
  -h, --help            show this help message and exit
  -t {tr,sep,python}, --type {tr,sep,python}
                        model file type: tr=transducer for RMC, python=native python code, sep=separability
  -v, --verbosity       increase output verbosity (-v, -vv, -vvv)
  -a, --auto            show the final automaton
  -r, --rs, --no-rs     Rivest-Schapire counterexample analysis
  --shorten, --no-shorten
                        R-S will look for the shortest distinguishing suffixes
  --strict, --no-strict
                        strict/non-strict MAT (returns False/True when unknown)
  --sanity              Sanity checks
```

Automaton visualisation (option -a) requires the `dot` binary (apt install graphviz)
and `feh` as image viewer.

## Example run

```
src/run.py -t python evenprot2 -v
```


