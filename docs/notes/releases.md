---
title: A release is a signed tag on main, packaged and signed by the release workflow
type: note
summary: The maintainer pushes a signed version tag on a main commit; the release workflow packages the crate from a clean tree, signs the package and its SHA256SUMS with a keyless GitHub artifact attestation, and puts them on a draft release that the maintainer reviews and publishes. A published release is never changed.
status: evolving
created: 2026-12-02
---

# A release is a signed tag on main, packaged and signed by the release workflow

No release is built on a developer's machine. The maintainer tags a commit on `main`, and `.github/workflows/release.yml` packages, signs and publishes it. A tag ruleset, "release tags", lets only repository admins create, move or delete a `v*` tag, so no other account, token or app can start a release for a tag. The verify commands in SECURITY.md pin the tag with `--source-ref`, so a signature made by a run on a branch doesn't pass them. [GOVERNANCE.md](../../GOVERNANCE.md) assigns the job to the maintainer, and [SECURITY.md](../../SECURITY.md#verifying-a-release) tells users how to verify what ships.

## Cutting a release

1. Set `version` in `Cargo.toml` and `tag` in the README's quick start to the release's version, through a pull request like any other change.
2. Pull `main` and tag the commit to release with a signed, annotated tag, then push the tag:

   ```sh
   git switch main && git pull
   git tag -s v0.1.0 -m "bounded-clock 0.1.0"
   git push origin v0.1.0
   ```

   Push only the tag, and let the workflow create the release. GitHub's "Create a new release" page publishes at once, with no package, and the workflow then refuses the tag. A published release is immutable: nothing can be added to it, and deleting it doesn't free its tag name. `v0.1.0` was lost this way, so the first signed release is 0.1.1.

3. The release workflow runs on the tag. When it finishes, a draft release holds the package and its `SHA256SUMS`, with notes GitHub generated from the merged pull requests.
4. Edit the draft's notes for people who build on the crate: what changed, and how to move code across any breaking change. Then publish it.

bounded-clock follows [Semantic Versioning](https://semver.org). Before 1.0, a change that breaks the API bumps the minor version, `0.1.0` to `0.2.0`; anything else bumps the patch version.

## What the workflow does

One job, `crate`, runs on the tag with only the permissions it needs. It:

1. Refuses the tag unless its commit is on `main`, and refuses a tag that already has a release, draft or published.
2. Packages the crate with `scripts/package.sh`: `cargo package` with locked dependencies and no build cache, which builds the packaged source to check it. It is the same packaging that `scripts/reproducible.sh` checks weekly, so anyone can package the tagged commit with the same toolchain and get the same bytes.
3. Refuses the tag unless it matches the version in `Cargo.toml`, then writes `bounded-clock-<version>.crate` and `SHA256SUMS`.
4. Signs both with a GitHub artifact attestation, and keeps the signed bundle as `bounded-clock.intoto.jsonl`.
5. Creates a draft release with the package, `SHA256SUMS` and the bundle.

## How signing works

An artifact attestation is a Sigstore signature over a provenance statement: which repository, workflow, commit and run built the file. The workflow gets a short-lived certificate for its own identity from GitHub's Sigstore instance, signs with it, and discards it. No long-lived signing key exists, so there is none to store, rotate, leak or hand to a successor.

A user checks a file with `gh attestation verify`, pinned to this repository, the release workflow and the release's tag, as SECURITY.md shows. The check fails unless the file was built and signed by `release.yml` in `dzong-labs/bounded-clock`, run for that tag.

The tag is signed separately, by the maintainer's own key, so `git tag -v` and GitHub's "Verified" badge show who cut the release. That key signs only the tag, never the artifacts.

## crates.io

The workflow doesn't publish to crates.io. Users depend on the crate through Git, by tag, or on a verified package by path. Publishing to crates.io is the maintainer's decision; it would need a crates.io token or trusted publishing, and a published version can't be replaced, only yanked.

## One-time setup

- A signing key for tags. With SSH: `git config --global gpg.format ssh` and `git config --global user.signingkey ~/.ssh/id_ed25519.pub`, and the public key added to GitHub as a signing key.

## If a run fails

A version's files are signed once. If a run fails after creating the draft, delete the draft release, which is never public, then run the job again. A re-run builds the tagged commit, `release.yml` included, so if the cause was in the repository, merge the fix, delete the draft release and the tag, and tag again. A published release stays as it is; a fix ships as a new version.

A run that fails after signing but before creating the draft leaves an attestation with no release, so that version's files are signed twice when the job runs again.
