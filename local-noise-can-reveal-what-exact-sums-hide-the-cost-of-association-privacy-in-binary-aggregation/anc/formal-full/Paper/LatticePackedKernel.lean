import Init

set_option autoImplicit false

namespace Paper

def packedDigitMask (N p w : Nat) : Nat :=
  ((2^w)^N-1) / (2^w-1) * (2^p-1)

def packedRoundedMultiply (N p l a b : Nat) : Nat :=
  let B := 2^(p+l)
  ((a*b % (B^N-1))/2^p) &&& packedDigitMask N l (p+l)

def packedPowerLoop (N p l : Nat) (pair current count : Nat) : Nat :=
  if _h : count = 0 then current else
    packedPowerLoop N p l (packedRoundedMultiply N p l pair pair)
      (if count % 2 = 0 then current else packedRoundedMultiply N p l current pair) (count/2)
termination_by count
decreasing_by omega

def packedAxisInterval (B stride start length : Nat) : Nat :=
  ((B^stride)^length-1)/(B^stride-1) * (B^stride)^start

def packedBlockScore (P Q w : Nat) : Nat :=
  let B := 2^w
  let M := B^(P*Q)-1
  let px := packedAxisInterval B Q (P/2+1) (P-(P/2+1))
  let nx := packedAxisInterval B Q 1 (P/2)
  let py := packedAxisInterval B P (Q/2+1) (Q-(Q/2+1))
  let ny := packedAxisInterval B P 1 (Q/2)
  let ties := packedAxisInterval B Q 0 P + packedAxisInterval B P 0 Q - 1
  ties + 2*((px*ny)%M+(nx*py)%M)

def packedBlockScoreNumerator (P Q w z : Nat) : Nat :=
  let B := 2^w
  ((z*packedBlockScore P Q w) % (B^(P*Q)-1)) % B


def packedBlockRow (P Q w a b : Nat) (coefficient : Nat → Nat → Nat) (negate : Bool) : Nat :=
  (List.range (a+1)).foldl (fun result x =>
    (List.range (b+1)).foldl (fun result y =>
      let index := (Q*x+P*y)%(P*Q)
      let index := if negate then (P*Q-index)%(P*Q) else index
      result + (coefficient x y <<< (w*index))) result) 0


def packedBlockRowFast (P Q w a b : Nat) (coefficient : Nat → Nat → Nat) (negate : Bool) : Nat :=
  if negate then
    let span := Q*a+P*b
    let reversed := packedBlockRow P Q w a b
      (fun x y => if x=a ∧ y=b then 0 else coefficient (a-x) (b-y)) false
    (reversed <<< (w*(P*Q-span))) + coefficient 0 0
  else packedBlockRow P Q w a b coefficient false

end Paper



