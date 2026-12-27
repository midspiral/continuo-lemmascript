export * from "./continuo.js"

import type { BinOpKind, Expr, ErrorCode, NodeId, Value } from "./continuo.js"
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

export function binOp(op: BinOpKind, left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op, left, right }
}

export function sub(left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op: "Sub", left, right }
}

export function mul(left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op: "Mul", left, right }
}

export function div(left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op: "Div", left, right }
}

export function less(left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op: "Less", left, right }
}

export function lessEq(left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op: "LessEq", left, right }
}

export function greaterEq(left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op: "GreaterEq", left, right }
}

export function eq(left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op: "Eq", left, right }
}

export function notEq(left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op: "NotEq", left, right }
}

export function minExpr(left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op: "Min", left, right }
}

export function maxExpr(left: Expr, right: Expr): Expr {
  return { tag: "BinOp", op: "Max", left, right }
}
