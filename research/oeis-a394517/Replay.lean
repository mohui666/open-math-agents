import Std

/-!
Executable strategy replay for OEIS A394517. The certificate is a stream of
indices of legal moves. At the opponent's turn the verifier tries every move.
Usage: Replay lower lower.policy or Replay upper upper.policy.
-/
namespace SnakeReplay

abbrev Mask := UInt64

def bit (v : Nat) : Mask := (1 : UInt64) <<< v.toUInt64

def adjacent (u v : Nat) : Bool :=
  let r := u / 7
  let c := u % 7
  let s := v / 7
  let d := v % 7
  (r == s && (c+1 == d || d+1 == c)) || (c == d && (r+1 == s || s+1 == r))

def neighbors : Array (Array Nat) :=
  (Array.range 49).map fun u => (Array.range 49).filter (adjacent u)

def bitMask (vs : Array Nat) : Mask := vs.foldl (fun m v => m ||| bit v) 0

def around : Array Mask := neighbors.map bitMask
def board : Mask := bit 49 - 1
def leftEdge : Mask := bitMask ((Array.range 7).map (· * 7))
def rightEdge : Mask := leftEdge <<< 6

def spread (m : Mask) : Mask :=
  ((m &&& ~~~leftEdge) >>> 1) ||| ((m &&& ~~~rightEdge) <<< 1) ||| (m >>> 7) ||| (m <<< 7)

def accessible (free seeds : Mask) : Mask := Id.run do
  let mut seen := seeds
  for _ in [:49] do
    let next := seen ||| (spread seen &&& free)
    if next == seen then break
    seen := next
  return seen

def cardinality (m : Mask) : Nat := Id.run do
  let mut v := m
  let mut n := 0
  while v != 0 do
    v := v &&& (v - 1)
    n := n + 1
  return n

def transform (s v : Nat) : Nat :=
  let (r,c) := if s % 2 == 1 then (v % 7, v / 7) else (v / 7, v % 7)
  (if s / 2 % 2 == 1 then 6-r else r) * 7 + (if s / 4 == 1 then 6-c else c)

def orbitRepresentative (a b : Nat) : Nat × Nat :=
  (List.range 8).foldl (fun best s =>
    let u := transform s a
    let v := transform s b
    let x := min u v
    let y := max u v
    if x < best.1 || (x == best.1 && y < best.2) then (x,y) else best) (a,b)

def starts : List (Nat × Nat) := (List.range 49).flatMap fun a =>
  (neighbors[a]!).toList.filterMap fun b =>
    if a < b && orbitRepresentative a b == (a,b) then some (a,b) else none

structure TipOrbit where
  tag : Nat
  maps : Array Nat
  deriving Inhabited

-- Vertex 49 represents an endpoint that can never move again.
def mapTip (s v : Nat) : Nat := if v == 49 then 49 else transform s v

def tipOrbit (a b : Nat) : TipOrbit := Id.run do
  let codes := (Array.range 8).map fun s =>
    let x := mapTip s a
    let y := mapTip s b
    64 * min x y + max x y
  let tag := codes.foldl min (64*49+49)
  return ⟨tag, (Array.range 8).filter (fun s => codes[s]! == tag)⟩

def orbits : Array TipOrbit := (Array.range 2500).map fun i => tipOrbit (i/50) (i%50)

def rowImages : Array (Array (Array Mask)) := (Array.range 8).map fun s =>
  (Array.range 7).map fun row => (Array.range 128).map fun bits =>
    (List.range 7).foldl (fun image col =>
      if bits.testBit col then image ||| bit (transform s (7*row+col)) else image) 0

def continuationKey (free : Mask) (a b : Nat) : Mask := Id.run do
  let x := if free &&& around[a]! == 0 then 49 else a
  let y := if free &&& around[b]! == 0 then 49 else b
  let orbit := orbits[x*50+y]!
  let mut best := board
  for s in orbit.maps do
    let mut rest := free
    let mut image : Mask := 0
    for row in [:7] do
      image := image ||| rowImages[s]![row]![(rest &&& 127).toNat]!
      rest := rest >>> 7
    best := min best image
  return best ||| (orbit.tag.toUInt64 <<< 49)

/-- Each occupied slot stores the entire key. Zero denotes an empty slot because
each expanded position has at least one reachable free vertex. Capacities are powers of two. -/
structure Seen where
  slots : Array Nat
  count : Nat := 0

def findSlot (slots : Array Nat) (key : Nat) : Nat := Id.run do
  let x := key.toUInt64
  let y := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (y ^^^ (y >>> 27)) * 0x94d049bb133111eb
  let mask := slots.size - 1
  let mut i := (z ^^^ (z >>> 31)).toNat &&& mask
  for _ in [:slots.size] do
    if slots[i]! == 0 || slots[i]! == key then return i
    i := (i + 1) &&& mask
  return slots.size

def Seen.insert (seen : Seen) (key : Nat) : Bool × Seen := Id.run do
  let ⟨slots, count⟩ := seen
  let i := findSlot slots key
  if slots[i]! == key then return (true, ⟨slots,count⟩)
  let mut slots := slots.set! i key
  if 4 * (count+1) > 3 * slots.size then
    let mut larger := Array.replicate (2 * slots.size) 0
    for k in slots do
      if k != 0 then larger := larger.set! (findSlot larger k) k
    slots := larger
  return (false, ⟨slots,count+1⟩)


abbrev SuffixTables := Array (IO.Ref (Array Nat))
def suffixSize : Nat := 2^18

/-- Decide a short suffix by trying legal moves until the player to move has a
sufficient reply. Each depth has a bounded cache; the complete key must match. -/
def survives (tables : SuffixTables) (steps : Nat) (used : Mask) (a b length : Nat) : IO Bool := do
  match steps with
  | 0 => return true
  | rem+1 =>
    let free := board ^^^ used
    let seeds := (around[a]! ||| around[b]!) &&& free
    if seeds == 0 then return false
    if rem == 0 then return true
    let region := accessible free seeds
    if cardinality region < rem+1 then return false
    let key := continuationKey region a b
    let some table := tables[rem]? | throw (IO.userError "invalid suffix depth")
    let mixed := (key ^^^ (key >>> 30)) * 0x94d049bb133111eb
    let i := (mixed ^^^ (mixed >>> 31)).toNat &&& (suffixSize-1)
    let saved := (← table.get)[i]!
    if saved >>> 1 == key.toNat then return (saved &&& 1 == 1)
    let snake := length % 2 == 0
    for (tip,other) in [(a,b),(b,a)] do
      for v in neighbors[tip]! do
        if free &&& bit v != 0 then
          let child ← survives tables rem (used ||| bit v) v other (length+1)
          if child == snake then
            table.modify (·.set! i (2*key.toNat + (if snake then 1 else 0)))
            return snake
    table.modify (·.set! i (2*key.toNat + (if snake then 0 else 1)))
    return !snake

structure Context where
  lower : Bool
  target : Nat
  policy : ByteArray
  cursor : IO.Ref Nat
  checked : Array (IO.Ref Seen)
  suffix : SuffixTables

def visit (ctx : Context) (fuel : Nat) (used : Mask) (first last length : Nat) : IO Unit := do
  if length ≥ ctx.target then
    unless ctx.lower do throw (IO.userError "the upper threshold was reached")
    return
  if length == 24 then
    let canReach ← survives ctx.suffix (ctx.target-length) used first last length
    unless canReach == ctx.lower do
      throw (IO.userError "the policy reached a suffix with the wrong minimax value")
    return
  let a := min first last
  let b := max first last
  let free := board ^^^ used
  let seeds := (around[a]! ||| around[b]!) &&& free
  if seeds == 0 then
    if ctx.lower then throw (IO.userError "the lower strategy ended too early")
    return
  let region := accessible free seeds
  if !ctx.lower && length + cardinality region < ctx.target then return
  let key := continuationKey region a b
  let some layer := ctx.checked[length]? | throw (IO.userError "invalid path length")
  let duplicate ← layer.modifyGet (·.insert key.toNat)
  if duplicate then return
  let mut moves : Array (Nat × Nat) := #[]
  for (tip,other) in [(a,b),(b,a)] do
    for v in neighbors[tip]! do
      if used &&& bit v == 0 then moves := moves.push (v,other)
  if (length % 2 == 0) == ctx.lower && moves.size > 1 then
    let i ← ctx.cursor.get
    if i ≥ ctx.policy.size then throw (IO.userError "the policy ended too early")
    let code := ctx.policy[i]!.toNat
    if code < 48 || code ≥ 48 + moves.size then throw (IO.userError "illegal policy move")
    ctx.cursor.set (i+1)
    moves := #[moves[code-48]!]
  match fuel with
  | 0 => throw (IO.userError "board capacity exceeded")
  | remaining+1 =>
    for (next,other) in moves do
      visit ctx remaining (used ||| bit next) next other (length+1)

def run (lower : Bool) (file : System.FilePath) : IO Unit := do
  let data ← IO.FS.readBinFile file
  let checked ← (Array.range 49).mapM fun _ => IO.mkRef ({slots := Array.replicate 256 0} : Seen)
  let suffix ← (Array.range (if lower then 14 else 15)).mapM fun _ =>
    IO.mkRef (Array.replicate suffixSize 0)
  let ctx : Context := ⟨lower, if lower then 38 else 39, data, ← IO.mkRef 0, checked, suffix⟩
  unless starts.length == 12 do throw (IO.userError "opening orbit count")
  let roots := if lower then [(0,1)] else starts
  for (a,b) in roots do visit ctx 47 (bit a ||| bit b) a b 1
  let consumed ← ctx.cursor.get
  unless consumed == data.size do throw (IO.userError "unused policy choices")
  let n ← ctx.checked.foldlM (init := 0) fun total layer => do
    return total + (← layer.get).count
  IO.println s!"threshold {ctx.target}, positions {n}, choices {consumed}"

end SnakeReplay

def main (args : List String) : IO UInt32 := do
  match args with
  | ["lower",file] => SnakeReplay.run true file
  | ["upper",file] => SnakeReplay.run false file
  | _ => IO.eprintln "Usage: Replay {lower|upper} FILE"; return 2
  return 0
