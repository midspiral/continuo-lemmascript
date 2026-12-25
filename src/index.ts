export * from "./continuo.js"

import type { Expr, ErrorCode, NodeId, Value } from "./continuo.js"
import { isSafeInt } from "./continuo.js"

// Ergonomic constructors + adapter-level numeric input validation (DESIGN.md §3)

export function numVal(n: number): Value {
  if (!Number.isSafeInteger(n) || !isSafeInt(n)) {
    throw new RangeError(`Unsupported numeric input (expected safe integer): ${String(n)}`)
  }
  return { tag: "Num", value: n === 0 ? 0 : n }
}

export function boolVal(b: boolean): Value {
  return { tag: "Bool", value: b }
}

export function strVal(s: string): Value {
  return { tag: "Str", value: s }
}

export function emptyVal(): Value {
  return { tag: "Empty" }
}

export function errVal(code: ErrorCode): Value {
  return { tag: "Err", code }
}

export function lit(value: Value): Expr {
  if (value.tag === "Num") {
    return { tag: "Lit", value: numVal(value.value) }
  }
  return { tag: "Lit", value }
}

export function litNum(n: number): Expr {
  return { tag: "Lit", value: numVal(n) }
}

export function litBool(b: boolean): Expr {
  return { tag: "Lit", value: boolVal(b) }
}

export function litStr(s: string): Expr {
  return { tag: "Lit", value: strVal(s) }
}

export function litEmpty(): Expr {
  return { tag: "Lit", value: emptyVal() }
}

export function litErr(code: ErrorCode): Expr {
  return { tag: "Lit", value: errVal(code) }
}

export function ref(id: NodeId): Expr {
  return { tag: "Ref", id }
}

export function add(left: Expr, right: Expr): Expr {
  return { tag: "Add", left, right }
}

export function greater(left: Expr, right: Expr): Expr {
  return { tag: "Greater", left, right }
}

export function ifExpr(test: Expr, yes: Expr, no: Expr): Expr {
  return { tag: "If", test, yes, no }
}

export function ifError(tryExpr: Expr, fallback: Expr): Expr {
  return { tag: "IfError", tryExpr, fallback }
}

export function blankToZero(inner: Expr): Expr {
  return { tag: "BlankToZero", inner }
}
