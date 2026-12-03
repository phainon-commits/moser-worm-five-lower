import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure441
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [3,34246877873207040,4,4,0,2,1,0,31525167399045376,5,4,0,2,1,3,0,6285548765675520,5,4,0,2,8,1,0],.cheap,.fan [1,72057594037927936,4,4,2,8,1,0],.fan [2,27404212466025728,5,0,2,8,1,4,0,44653381571902208,5,0,2,1,3,4,0],.fan [2,69629260164275968,5,4,0,2,1,3,0,2428333873651968,4,4,2,8,1,0],.fan [1,72057594037927936,5,4,2,8,1,3,0],.fan [3,24024310834356992,4,4,0,8,1,0,42395928500177664,5,4,0,8,1,3,0,5637354703393280,5,4,0,2,8,1,0],.fan [3,37836386574737920,4,4,0,2,1,0,29386417053664512,5,4,0,2,1,3,0,4834790409525504,4,4,2,1,3,0],.fan [3,26665462371900928,4,4,0,12,1,0,35973682555898112,5,4,0,12,1,3,0,9418449110128896,4,4,7,12,5,0]],[9,10,11,12,13,14,15,16,3,6,6,2,12,17,18,6,17,3,2,0,19,4,20,4,21,4,1,0,0]⟩
theorem located : AngleRoots.atRoot 441 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 441 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure441
namespace FifthStrict.OriginalPure827
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [3,43527312233319680,4,0,6,1,4,0,2195395927566336,5,0,2,6,7,4,0,26334885877041920,5,0,5,6,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,4,0,6,1,0],.corner [2,42598385291297792,5,4,2,6,1,8,0,29459208746630144,5,4,2,6,1,3,0] [1,0,0],.fan [3,6058800810721536,6,3,4,0,2,6,1,2,2,5,1,1,2,1,0,0,56350923405825792,5,0,5,6,1,8,0,9647869821380608,5,0,2,1,8,4,0],.fan [1,72057594037927936,6,6,1,8,4,0,2,2,0,3,1,1,1,1,0,0],.fan [1,72057594037927936,6,1,3,4,0,2,6,2,0,3,1,1,3,1,0,0],.fan [1,72057594037927936,6,1,3,4,0,5,6,0],.fan [1,72057594037927936,4,0,6,1,4,0],.fan [1,72057594037927936,5,0,2,6,7,4,0],.fan [1,72057594037927936,4,0,2,11,4,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,1,11,0,11,9,12,13,14,15,16,3,5,17,4,18,4,3,19,5,6,20,7,21,2,1,0,0]⟩
theorem located : AngleRoots.atRoot 827 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 827 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure827
