import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure939
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(113187804032455044,226375608064910089),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,5,0,5,6,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [3,47431041239092224,4,0,6,1,10,0,19552892170639616,5,0,5,6,1,10,0,5073660628196096,4,0,5,6,7,0],.fan [2,38172891678169600,5,2,6,1,3,4,0,33884702359758336,5,4,2,6,1,8,0],.fan [3,31982961301747200,4,0,6,1,8,0,31990126690893824,5,0,5,6,1,8,0,8084506045286912,5,0,5,6,7,8,0],.fan [1,72057594037927936,5,0,5,6,1,8,0],.corner [3,28721468582403584,5,0,2,1,3,4,0,10293151197703936,5,0,6,1,3,4,0,33042974257820416,5,0,2,6,1,8,0] [5,0,0],.fan [1,72057594037927936,6,0,5,6,1,7,8,2,1,5,1,1,6,1,0,0],.fan [4,39957219859151872,5,0,6,1,3,4,0,27752751220171008,5,0,5,6,1,4,0,3313011424101632,5,0,6,7,1,4,0,1034611534503424,4,0,6,7,4,0]],[9,9,9,10,11,9,12,1,13,0,1,2,6,9,4,6,9,4,6,9,4,13,11,14,14,15,16,17,1,18,19,1,6,3,20,4,2,14,8,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 939 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 939 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure939
