# Optional search, not a dependency of the proofs.
$ErrorActionPreference='Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'Search.cs') -CompilerOptions '/optimize+' -ErrorAction Stop
[PureSearch]::Run(2,9,12)
[PureSearch]::Run(11,16,6)
