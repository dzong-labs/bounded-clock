# Accessibility

bounded-clock should be usable by everyone who builds on it or contributes to it, including people who use a screen reader, a braille display, screen magnification or voice control. bounded-clock is a library, so for most people that means its error messages, the output of its example, and its documentation.

## Priorities

- **Errors that say what happened.** Each error and fault has a message that names what went wrong in words, such as `2 of the NTP servers answered; a sync needs 3` or `the key exchange response is too long`, so it can be acted on without seeing anything else. Each is also a typed value, `ClockError`, `ClockFault` or `NtsError`, so a service can present it in its own words.
- **Plain-text output.** The `watch` example prints plain text: no color, no cursor movement, no progress animations, no box drawing. Nothing is conveyed by color or layout alone, so output reads the same in a screen reader, a braille display or a log viewer.
- **Status as data.** `ClockStatus` is a plain struct that a service exports as metrics or logs, in whatever form its own tools read.
- **Accessible documentation.** The docs are Markdown in the repository, rendered by GitHub, with a logical heading order, descriptive link text, real lists and tables with headers. A diagram, if one is added, comes with a text description.

bounded-clock makes no claim of conformance to WCAG or another standard. These priorities are its working goals.

## Contributor expectations

- **Errors and output**
  - Write error messages that name what went wrong, in words.
  - Keep the example's output plain text. Don't add color, spinners or other terminal effects, and never convey meaning by color or position alone.
- **Documentation**
  - Use a logical heading order without skipping levels, and real Markdown lists and tables.
  - Use descriptive link text, never "click here".
  - Describe any image or diagram in text nearby.
- **Review.** Note any change to how errors, output or docs read in the pull request. No automated accessibility checks run in CI today.

## Reporting accessibility issues

If something in bounded-clock, its errors or its docs is hard or impossible for you to use, please tell us. An accessibility report is expertise, not a complaint.

1. Open an issue with the [accessibility issue form](https://github.com/dzong-labs/bounded-clock/issues/new?template=accessibility.yml).
2. Include, when you can:
   - What you were trying to do, and what got in the way.
   - Where: the error, the example's output, the file or the doc page.
   - Your operating system, terminal or editor and assistive technology, with versions.
   - A recording or screenshot, only if you're comfortable sharing one.

You never need to describe a disability or share personal information.

### Severity

The maintainer assigns severity during triage; you don't need to.

- **Critical:** you can't complete a core task, such as reading a fault's message or the setup docs.
- **Serious:** a task is significantly harder, but a workaround exists.
- **Moderate:** an annoyance or an inconsistency.
- **Minor:** little effect on use.

### How we respond

- We reply to every report respectfully and acknowledge the barrier you hit.
- We explain the next steps and any known limitation or dependency involved.
- Where we can, we suggest a workaround while a fix is in progress.
- We post updates on the issue when its status or timeline changes.
- We may ask you to confirm that a fix works before closing the issue.

### Resolution expectations

Targets start when the issue is opened:

- **Critical:** within 30 days.
- **Serious:** within 60 days.
- **Moderate and minor:** within 90 days.

If a target slips, we say why on the issue, share any workaround, and give a new date.

## Ownership and maintenance

The maintainer, Mark Lauter, owns accessibility, as [GOVERNANCE.md](GOVERNANCE.md) describes. That covers triaging reports, tracking known barriers, giving status updates, and keeping this document current.

## Supported environments

- **The crate:** any editor or IDE that builds Rust. Its errors are plain text, and its types and messages read the same with any assistive technology.
- **The `watch` example:** any terminal on Linux or Windows. Its output is plain text, so it works with terminal screen readers such as Orca, and with NVDA, JAWS or VoiceOver through a terminal emulator.
- **The documentation:** GitHub's web interface, in any browser and with any assistive technology that GitHub supports.

bounded-clock has no graphical interface or web pages of its own.

## Known limitations

- The public API has no rustdoc comments; the README and [the clock's spec](docs/specs/clock.md) describe it instead.

Please open an accessibility issue if you find another barrier.

## Feedback

Suggestions for this document or for bounded-clock's accessibility practices are welcome as an issue or a pull request. Report an active barrier through the issue form above.
