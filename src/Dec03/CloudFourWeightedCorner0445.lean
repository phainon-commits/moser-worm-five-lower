import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0445
def c28321 : Cut := ⟨28321,[(63668139768255964,66026219018932111),(328952055469322472,332489174345336692),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-8610882487532389,-6699515894575569),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]⟩
def f28321 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t28321 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c28877 : Cut := ⟨28877,[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-10763603109415486,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f28877 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t28877 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c30360 : Cut := ⟨30360,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f30360 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30360 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (0,1) .done .done) .done))
def c34205 : Cut := ⟨34205,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f34205 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 2, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34205 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) .done (.branch (1,0) .done .done)))
def c34362 : Cut := ⟨34362,[(4716158501352293,5895198126690366),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,4574531321501581)]⟩
def f34362 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 12, 0, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t34362 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
def c34509 : Cut := ⟨34509,[(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,14483326361772204),(-18229746232144034,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]⟩
def f34509 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t34509 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c34784 : Cut := ⟨34784,[(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-11301783264886261,-10763603109415486),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6462083960492776,0)]⟩
def f34784 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 3, 1, 5, 0, 6]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t34784 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c2492 : Cut := ⟨2492,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2492 : AnnotatedLeaf := [⟨⟨9958523859413641,[0, 2, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨62099070178514294,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2492 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c28321,c28877,c30360,c34205,c34362,c34509,c34784,c2492]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28321,t28321,c28321.box),(f28877,t28877,c28877.box),(f30360,t30360,c30360.box),(f34205,t34205,c34205.box),(f34362,t34362,c34362.box),(f34509,t34509,c34509.box),(f34784,t34784,c34784.box),(f2492,t2492,c2492.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28321 : FifthStrict.CornerKernel.rawCheck f28321 t28321 c28321.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28321 : StrictCut c28321 := physical c28321 f28321 t28321 check28321
theorem check28877 : FifthStrict.CornerKernel.rawCheck f28877 t28877 c28877.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28877 : StrictCut c28877 := physical c28877 f28877 t28877 check28877
theorem check30360 : FifthStrict.CornerKernel.rawCheck f30360 t30360 c30360.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30360 : StrictCut c30360 := physical c30360 f30360 t30360 check30360
theorem check34205 : FifthStrict.CornerKernel.rawCheck f34205 t34205 c34205.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34205 : StrictCut c34205 := physical c34205 f34205 t34205 check34205
theorem check34362 : FifthStrict.CornerKernel.rawCheck f34362 t34362 c34362.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34362 : StrictCut c34362 := physical c34362 f34362 t34362 check34362
theorem check34509 : FifthStrict.CornerKernel.rawCheck f34509 t34509 c34509.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34509 : StrictCut c34509 := physical c34509 f34509 t34509 check34509
theorem check34784 : FifthStrict.CornerKernel.rawCheck f34784 t34784 c34784.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34784 : StrictCut c34784 := physical c34784 f34784 t34784 check34784
theorem check2492 : FifthStrict.CornerKernel.rawCheck f2492 t2492 c2492.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2492 : StrictCut c2492 := physical c2492 f2492 t2492 check2492
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28321
  · exact area28877
  · exact area30360
  · exact area34205
  · exact area34362
  · exact area34509
  · exact area34784
  · exact area2492
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0445
