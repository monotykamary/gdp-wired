export function a(xs: boolean[]) {
  return xs.flatMap(() => xs).map(x => !x)
}

export function b(xs: boolean[]) {
  return xs.map(x => !x).flatMap((_, i, ys) => ys)
}

export const reversed = (xs: boolean[]) => xs.flatMap(() => xs).map(x => !x).toReversed()

export function paired(xs: readonly boolean[]) {
  return xs.flatMap(() => xs.toReversed()).toReversed().map(x => !x)
}

export const constant = (xs: boolean[]) => xs.map(() => true).toReversed().flatMap((_, i, a) => a)

export const missingMap = (xs: boolean[]) => xs.flatMap(() => xs)
