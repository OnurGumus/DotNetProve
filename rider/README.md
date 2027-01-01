# DotNetProve for Rider

Check a C# or F# project while editing in Rider. A failed proof can show
**Fails when n = 2147483647** beside the contract. Click that input or the
verdict above a method to see the result and the project log.

## Install and try it

1. Use Rider 2026.3 and a .NET 10 or newer SDK. The ZIP includes DotNetProve
   and Z3 for macOS, Windows and Linux on x64 and Arm64.
2. In **Settings → Plugins**, open the gear menu and choose **Install Plugin
   from Disk…**. Select the ZIP itself and restart if prompted.
3. Open a trusted local SDK-style project. Try the [C# or F# counter
   example](../vscode/README.md#get-started) in a source file included by
   your project. Check that the failing input appears beside the Ensures
   clause. Replacing `n + 1` with `n` should change the example to zero.
4. Use **Tools → DotNetProve: Check Project** to check explicitly. Open
   **View → Tool Windows → DotNetProve** to inspect the log, stop a check,
   adjust the per-query timeout, or toggle automatic checks, unsaved edits
   and coverage. Settings are saved per Rider project.

## What gets checked

The selected source file determines the nearest matching project under
the workspace root. If the directory contains several matching projects,
open the intended project file as text and check explicitly. Automatic
checking starts when the selected file contains a recognizable contract or
annotation, or you have already checked that project. Switching projects
replaces the displayed results.

An edit clears previous annotations and cancels the running check. After
1.5 seconds of inactivity (900 ms on save), a private Release build enables
`CONTRACTS_FULL` and portable symbols. It uses temporary copies of unsaved
sources inside the workspace, including F# signature files. Save changes to
project files, policy and build settings before checking. With unsaved
checks disabled, save all changed project sources first. Builds may restore
packages and run project targets. Only use projects you trust.

Each target framework runs separately with its evaluated native width.
The badge shows the most severe verdict at each location. Click for
per-target details. A skipped, undecided, missing or timed-out check leaves
the claim open. An expected negative test can pass by finding a failure.
A conditional proof relies on assumptions. The project timeout is two
minutes, with a default of five seconds per solver query.

Optional coverage marks proven points in green, partial or conditional
coverage in amber, missing evidence in grey and reported violations in
red. Green requires unconditional evidence for every mapped point and
width reported on that line. Coverage describes proof evidence, not
runtime reachability.

This first version targets managed projects. It does not support Zero
targets, whole-solution scheduling, contract discovery or verified fixes.
The editor uses portable debug locations and a short declaration search.
Optimized methods can have imprecise or missing source locations. Use the
tool window for the complete diagnostics.

## Build and test

Use JDK 25, the .NET SDK and the Gradle wrapper. The build uses
`RIDER_HOME` or `/Applications/Rider.app` when available. Otherwise Gradle
resolves the pinned Rider distribution. From the repository root run

```sh
scripts/fetch-z3.sh
cd rider
./gradlew test verifyPluginStructure verifyPlugin buildPlugin
```

The installable archive is in `rider/build/distributions/`. Tests unpack
the archive and run the bundled engine and solver against C# and F#
projects, including unsaved fixes, native widths and a missing proof.
The editor test uses the IntelliJ application test fixture. Use
`./gradlew runIde` for a separate Rider sandbox with the plugin loaded.
