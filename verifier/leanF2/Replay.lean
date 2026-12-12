import Low
namespace BinaryCover

private def natural (s : String) := s.toNat?.getD 0
private def parseCell (s : String) : Cell :=
  if s.isEmpty then [] else
    (s.splitOn " ").map fun a =>
      let t := (a.splitOn ":").map natural
      (axis (t.headD 0),t.drop 1)

private def cells (s : String) : Array Cell := Id.run do
  let mut a := #[]
  for line in s.splitOn "\n" do
    a := a.push (parseCell line.trimAscii.toString)
  return a

private def readTree (s : String) : Array (List ℕ) := Id.run do
  let mut a := #[]
  for line in s.splitOn "\n" do
    if !line.trimAscii.isEmpty then
      a := a.push ((line.trimAscii.toString.splitOn " ").map natural)
  return a

def data : Data :=
  let rows := cells (include_str "rows.dat")
  ⟨rows,cells (include_str "plans.dat"),readTree (include_str "tree.dat"),indexRows rows⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem replay : verify data 40 212272 [] = true := by native_decide

end BinaryCover
