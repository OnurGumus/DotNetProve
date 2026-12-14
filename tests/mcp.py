"""Exercise the installed-style CLI over real MCP stdio, including cleanup."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def exercise(server, root, scratch):
    sequence = 0

    def send(method, params):
        nonlocal sequence
        sequence += 1
        message = dict(jsonrpc="2.0", method=method, params=params)
        if not method.startswith("notifications/"):
            message["id"] = sequence
        print(json.dumps(message), file=server.stdin, flush=True)
        if "id" in message:
            response = json.loads(server.stdout.readline())
            assert response.get("id") == sequence and "result" in response, response
            return response["result"]

    def snapshot():
        return {p.relative_to(root): p.read_bytes() if p.is_file() else None for p in root.rglob("*")}

    original = snapshot()

    def call(name, fail=False, **arguments):
        result = send("tools/call", dict(name=name, arguments=arguments))
        assert not list(scratch.glob("dotnet-prove-*")), "left a temporary proof behind"
        assert snapshot() == original, "changed the target workspace"
        assert bool(result.get("isError")) == fail, result
        if fail:
            return result["content"][0]["text"]
        report = result["structuredContent"]
        assert json.loads(result["content"][0]["text"]) == report
        return report

    info = send("initialize", dict(protocolVersion="2025-06-18", capabilities={},
                                   clientInfo=dict(name="smoke", version="1")))
    assert "tools" in info["capabilities"]
    send("notifications/initialized", {})
    tools = {t["name"]: t for t in send("tools/list", {})["tools"]}
    assert {"prove_project", "prove_temporary"} <= tools.keys()
    assert "spec" in tools["prove_temporary"]["inputSchema"]["required"]
    assert "server root" in call("prove_project", fail=True, project="../outside.csproj")
    if os.name != "nt":
        assert "symbolic links" in call("prove_project", fail=True, project="link.csproj")
    assert "language" in call("prove_temporary", fail=True, project="TemporaryChecks.csproj", spec="x", language="unknown")
    assert "Build failed" in call("prove_temporary", fail=True, project="TemporaryChecks.csproj", spec="bad code!")

    # The target's default C# version predates the bundled annotation syntax.
    report = call("prove_temporary", project="TemporaryChecks.csproj", framework="netstandard2.1", spec="""
static class Checks {
    [Prove] static bool Larger(int n) => Counter.Next(n) > n;
    [Prove] static bool Matches(int n) => Counter.Next(n) == unchecked(n + 1);
    [Prove] static bool Empty() { Prove.Assume(false); return false; }
}""")
    checks = {c["method"]: c for c in report["checks"]}
    assert not report["expectationsMet"] and checks["Matches"]["status"] == "proved", report
    bad = checks["Larger"]
    assert bad["status"] == "refuted" and bad["source"]["line"] == 3, bad
    assert "2147483647" in bad["problems"][0]["counterexample"][0], bad
    assert checks["Empty"]["status"] == "error" and checks["Empty"]["diagnostics"][0]["code"] == "PROVE004", report

    report = call("prove_temporary", project="Counter.fsproj", spec="""module Checks
[<Prove>]
let matches (n: int) = Counter.next n = n + 1
[<Prove>]
let larger (n: int) = Counter.next n > n
""")
    checks = {c["method"]: c for c in report["checks"]}
    assert not report["expectationsMet"] and checks["matches"]["status"] == "proved", report
    assert checks["larger"]["status"] == "refuted" and "2147483647" in checks["larger"]["message"], report
    report = call("prove_project", project="TemporaryChecks.csproj", method="Expected")
    check, = report["checks"]
    assert report["expectationsMet"] and check["expectedFailure"] and check["status"] == "refuted", report
    report = call("prove_project", project="TemporaryChecks.csproj", method="Missing")
    assert not report["expectationsMet"] and report["error"] and not report["checks"], report
    report = call("prove_temporary", project="consumer/Consumer.csproj", spec="""
static class Specs {
    [Prove] static bool CallsConsumer(int n) => Checks.Double(n) == n + n;
}""")
    check, = report["checks"]
    assert check["status"] == "proved" and check["method"] == "CallsConsumer", report
    report = call("prove_project", project="consumer/Consumer.csproj")
    check, = report["checks"]
    assert check["status"] == "proved" and check["method"] == "PackageCall", report


with tempfile.TemporaryDirectory() as tmp:
    scratch = Path(tmp)
    root = scratch / "target & proof"
    root.mkdir()
    project = """<Project Sdk="Microsoft.NET.Sdk">
    <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
    <ItemGroup>{}</ItemGroup></Project>"""
    library = project.replace("net10.0", "netstandard2.1")
    (root / "TemporaryChecks.csproj").write_text(library.format('<Compile Remove="consumer/**/*.cs" />'))
    if os.name != "nt":
        (root / "link.csproj").symlink_to(root / "TemporaryChecks.csproj")
    (root / "Counter.cs").write_text("""
class ProveFailsAttribute : System.Attribute { }
public static class Counter {
    public static int Next(int n) => n + 1;
    [ProveFails] static bool Expected(int n) => Next(n) > n;
}
""")
    (root / "Counter.fsproj").write_text(project.format('<Compile Include="Counter.fs" />'))
    (root / "Counter.fs").write_text("module Counter\nlet next (n: int) = n + 1\n")
    # A library needs the package's implementation DLL next to its own output.
    package = scratch / "package"
    package.mkdir()
    (package / "ProofHelper.csproj").write_text(library.format(""))
    (package / "Helper.cs").write_text("public static class Helper { public static int Twice(int n) => n * 2; }")
    subprocess.run(["dotnet", "pack", "-o", str(scratch / "feed"), "--disable-build-servers", "-v:q"],
                   cwd=package, check=True)
    consumer = root / "consumer"
    consumer.mkdir()
    (consumer / "Consumer.csproj").write_text("""<Project Sdk="Microsoft.NET.Sdk">
    <PropertyGroup>
      <TargetFramework>netstandard2.1</TargetFramework>
      <RestoreSources>$(MSBuildProjectDirectory)/../../feed</RestoreSources>
      <RestorePackagesPath>$(MSBuildProjectDirectory)/../../packages</RestorePackagesPath>
    </PropertyGroup>
    <ItemGroup><PackageReference Include="ProofHelper" Version="1.0.0" /></ItemGroup>
    </Project>""")
    (consumer / "Checks.cs").write_text("""
class ProveAttribute : System.Attribute { }
public static class Checks {
    public static int Double(int n) => Helper.Twice(n);
    [Prove] static bool PackageCall(int n) => Double(n) == n + n;
}
""")
    env = dict(os.environ, TMPDIR=tmp, TEMP=tmp, TMP=tmp, PROVE_ONLY="Ignored", PROVE_KEEP="1",
               DOTNETPROVE_CACHE_FILE=str(root / "unexpected-cache"))
    with subprocess.Popen(["dotnet", sys.argv[1], "mcp", "--root", str(root)],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=env) as server:
        try:
            exercise(server, root, scratch)
        finally:
            server.stdin.close()
            server.wait(timeout=15)
        assert server.returncode == 0
print("ok   MCP temporary C# and F# proofs, project checks and cleanup")
