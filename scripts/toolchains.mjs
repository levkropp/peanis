// Exact stock compiler pins. The repository's lean-toolchain remains the
// historical default; compatibility runs select the other pin explicitly.
export const stockLeanPins = Object.freeze({
  '4.33.1': '819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
  '4.37.1': '6be762c4573d467cf3159beda61a8e74cc269a36'
})

export function stockLeanVersion(stdout) {
  const match = stdout.match(/Lean \(version ([\d.]+), [^,]+, commit ([0-9a-f]+), Release\)/)
  if (!match || stockLeanPins[match[1]] !== match[2])
    throw new Error('Use an exact supported official Lean release (4.33.1 or 4.37.1): '+stdout.trim())
  return match[1]
}
