import Dec03.Native270a17854b17914L17854R17914
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def original : Box := [(0,75458536021636699),(113187804032455044,169781706048682566),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
theorem address : (Partition.partGroups[8]?.bind fun row => row.cuts[14]?) = some original := by decide +kernel
theorem location : Historical.follow original [(0,false),(0,false),(4,false),(2,false),(7,true),(7,true),(8,false),(3,true),(0,true),(7,false),(2,false),(8,false),(2,false),(7,true),(4,false),(5,true),(1,true),(6,false),(8,false),(0,false)] = bxb17854_17914 := by decide +kernel
def retained : List (Nat × Box) := [(17854,[(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(0,7074237752028440),(-21757574346970227,0),(0,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
theorem retained_exact : remaining tgb17854_17914 bxb17854_17914 = retained := by decide +kernel
theorem cover (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : inBox nativeReal (nativeCoord p) 0 bxb17854_17914) : U4 < normArea5 p w ∨ ∃ i z, (i,z)∈retained ∧ inBox nativeReal (nativeCoord p) 0 z := by
  rw [← retained_exact]
  exact NativePartition.cover _ _ _ _ okb17854_17914 h
#print axioms cover
end FifthStrict.Native270a17854b17914
