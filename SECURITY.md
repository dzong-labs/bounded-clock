# Security

bounded-clock gives a bound on actual time that a service may order events by, such as transactions across machines. A flaw that lets a reading miss actual time reverses that order without an error, so please report one privately.

## Reporting a vulnerability

Report it through GitHub's private vulnerability reporting: [Report a vulnerability](https://github.com/dzong-labs/bounded-clock/security/advisories/new). Only the maintainers see the report.

Don't open a public issue, pull request or discussion for a vulnerability.

A useful report says:

- what an attacker can do, such as make a reading miss actual time without a fault, forge or alter an NTS reply the clock accepts, or make the clock panic, hang or use unbounded memory or threads;
- the version or commit, the platform, and the servers the clock was given;
- the steps or a test that reproduces it.

## What happens next

- An answer within 14 days, saying whether we confirm the flaw.
- For a confirmed critical flaw, a fix released within 7 days of confirming it. It comes before all other work.
- For a confirmed flaw rated medium or higher, a fix released within 60 days of the report, usually much sooner.
- A GitHub security advisory and a CVE for each confirmed flaw, published with the fix. The release notes name it: on [GitHub Releases](https://github.com/dzong-labs/bounded-clock/releases), and in [CHANGELOG.md](CHANGELOG.md) for 0.1.0.
- Credit in the advisory, unless you'd rather not be named.

Please give us until the fix is released before you disclose the flaw publicly.

## Verifying a release

Each release is packaged and signed by the [release workflow](.github/workflows/release.yml), never on a developer's machine. The crate's package, `bounded-clock-<version>.crate`, and its `SHA256SUMS` on the [GitHub release](https://github.com/dzong-labs/bounded-clock/releases) each carry a GitHub artifact attestation: a Sigstore signature, made with a short-lived certificate for that workflow, binding the file to the commit and workflow run that built it. There is no long-lived signing key to obtain or trust; the signature is checked against GitHub's public Sigstore trust root.

With the [GitHub CLI](https://cli.github.com):

```sh
gh attestation verify bounded-clock-<version>.crate --repo dzong-labs/bounded-clock --signer-workflow dzong-labs/bounded-clock/.github/workflows/release.yml --source-ref refs/tags/v<version>
gh attestation verify SHA256SUMS --repo dzong-labs/bounded-clock --signer-workflow dzong-labs/bounded-clock/.github/workflows/release.yml --source-ref refs/tags/v<version>
sha256sum -c SHA256SUMS
```

Each release also carries the signed provenance itself, `bounded-clock.intoto.jsonl`, so the package can be verified without asking GitHub for the attestation:

```sh
gh attestation verify bounded-clock-<version>.crate --bundle bounded-clock.intoto.jsonl --repo dzong-labs/bounded-clock --signer-workflow dzong-labs/bounded-clock/.github/workflows/release.yml --source-ref refs/tags/v<version>
```

Each fails unless the file was built and signed by this repository's release workflow, run for the tag `v<version>`. `--source-ref` matters: without it, a run of a workflow at that path on any branch would pass. Only repository admins can create a `v*` tag, and the workflow refuses a tag whose commit isn't on `main`, and refuses to change a published release. The package is reproducible: `scripts/reproducible.sh` packages the tagged commit twice, from two clones, and compares them bit for bit.

A `.crate` file is a gzipped tar of the crate's source, as crates.io serves it. To build against a verified package, unpack it and depend on it by path. A Git dependency on the release's tag, `v<version>`, builds the same source while the tag stays where it was released. The maintainer signs each release tag, and `git tag -v v<version>` checks the signature.

## Supported versions

bounded-clock is before 1.0. Only the latest release gets security fixes.

## Scope

In scope: the `bounded-clock` crate in this repository, its NTP and NTS client, its clocks, and the `watch` example where it would mislead someone who copies it.

Out of scope: flaws in a time server, in chrony or the kernel's clock, or in a dependency that bounded-clock uses as documented. Report those to their own projects. Tell us too if bounded-clock needs a change because of one.
