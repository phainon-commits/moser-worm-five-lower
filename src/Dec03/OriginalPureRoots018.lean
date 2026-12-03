import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure823
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [2,32113047388882176,4,2,1,8,0,0,39944546649045760,5,2,3,1,8,0,0],.fan [3,37836386574737920,4,2,1,4,0,0,29386417053664512,5,2,3,1,4,0,0,4834790409525504,4,2,3,1,4,0],.corner [1,72057594037927936,6,2,3,1,11,8,4,2,1,5,1,1,1,1,0,0] [6,5,10,1,0,0,0,0,0],.corner [1,72057594037927936,5,0,2,3,1,8,0] [0],.corner [1,72057594037927936,5,2,3,1,11,0,0] [0],.fan [1,72057594037927936,4,2,3,11,4,0],.fan [1,72057594037927936,5,2,3,1,8,4,0],.corner [1,72057594037927936,6,3,1,8,4,0,2,0] [6,0,0],.fan [2,66802899679816704,5,2,3,1,4,0,0,5254694358111232,4,2,3,1,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [2,64165253704740096,5,2,6,11,8,4,0,7892340333187840,5,2,1,7,8,4,0],.fan [2,60014800577767168,4,2,10,11,4,0,12042793460160768,5,2,1,10,11,4,0],.corner [4,17343529723188480,4,0,2,1,4,0,39619335858507520,5,0,2,3,1,4,0,8316700382542336,5,0,2,1,8,4,0,6778028073689600,5,0,2,6,1,4,0] [5,2,0,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,2,1,8,0,0]],[9,10,11,12,13,3,14,2,15,16,17,3,3,18,3,19,2,20,21,7,22,3,19,2,0,4,4,4,1,23,0,24,0]⟩
theorem located : AngleRoots.atRoot 823 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 823 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure823
namespace FifthStrict.OriginalPure503
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [1,72057594037927936,6,0,2,3,1,10,11,2,0,2,1,1,2,1,0,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,2,3,1,10,0],.fan [1,72057594037927936,5,0,2,3,5,6,0],.fan [2,46050715643461376,5,0,2,3,5,6,0,26006878394466560,4,2,3,5,6,0],.fan [1,72057594037927936,3,0,1,6,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,0,2,1,5,6,0]],[9,10,11,12,13,3,14,8,4,9,15,15,4,1,16,16,4,1,15,3,17,6,17,6,6,2,1,18,0,18,9,19,1,0,0]⟩
theorem located : AngleRoots.atRoot 503 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 503 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure503
