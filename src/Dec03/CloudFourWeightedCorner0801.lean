import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0801
def c19836 : Cut := ⟨19836,[(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19836 : AnnotatedLeaf := [⟨⟨61560511288329257,[0, 10, 3, 8, 4, 12]⟩,(.cut 2 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10497082749598678,[0, 10, 1, 8, 4, 12]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩]
def t19836 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done))
def c19918 : Cut := ⟨19918,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,10611356628042660),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19918 : AnnotatedLeaf := [⟨⟨47624017397631932,[0, 9, 2, 7, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24433576640296003,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t19918 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done) .done))
def c20117 : Cut := ⟨20117,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20117 : AnnotatedLeaf := [⟨⟨12206644556462500,[2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨59850949481465435,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t20117 : CornerProof.Search := (.branch (0,3) (.branch (0,1) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)) .done)
def c20839 : Cut := ⟨20839,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f20839 : AnnotatedLeaf := [⟨⟨24880581673512241,[0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47177012364415694,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20839 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) (.branch (2,1) .done .done) .done))) .done)
def c21197 : Cut := ⟨21197,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f21197 : AnnotatedLeaf := [⟨⟨868480349095213,[9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨71189113688832722,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t21197 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (2,3) .done .done) .done) .done)) .done)
def c21279 : Cut := ⟨21279,[(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f21279 : AnnotatedLeaf := [⟨⟨40686849505081377,[0, 9, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31370744532846558,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21279 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done) .done)
def c21416 : Cut := ⟨21416,[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11203745305317957),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]⟩
def f21416 : AnnotatedLeaf := [⟨⟨37064708592125860,[0, 9, 2, 3, 10, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨34992885445802075,[0, 9, 8, 5, 10, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t21416 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done) .done)
def c21814 : Cut := ⟨21814,[(70742377520284405,75458536021636699),(339563412097365133,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-16671864651923734,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]⟩
def f21814 : AnnotatedLeaf := [⟨⟨33196802356394657,[4, 9, 2, 1]⟩,.terminal⟩,⟨⟨38860791681533278,[2, 1, 3, 4, 9]⟩,.terminal⟩]
def t21814 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) .done (.branch (0,3) .done .done)) .done) .done))
def cuts : List Cut := [c19836,c19918,c20117,c20839,c21197,c21279,c21416,c21814]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19836,t19836,c19836.box),(f19918,t19918,c19918.box),(f20117,t20117,c20117.box),(f20839,t20839,c20839.box),(f21197,t21197,c21197.box),(f21279,t21279,c21279.box),(f21416,t21416,c21416.box),(f21814,t21814,c21814.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19836 : FifthStrict.CornerKernel.rawCheck f19836 t19836 c19836.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19836 : StrictCut c19836 := physical c19836 f19836 t19836 check19836
theorem check19918 : FifthStrict.CornerKernel.rawCheck f19918 t19918 c19918.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19918 : StrictCut c19918 := physical c19918 f19918 t19918 check19918
theorem check20117 : FifthStrict.CornerKernel.rawCheck f20117 t20117 c20117.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20117 : StrictCut c20117 := physical c20117 f20117 t20117 check20117
theorem check20839 : FifthStrict.CornerKernel.rawCheck f20839 t20839 c20839.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20839 : StrictCut c20839 := physical c20839 f20839 t20839 check20839
theorem check21197 : FifthStrict.CornerKernel.rawCheck f21197 t21197 c21197.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21197 : StrictCut c21197 := physical c21197 f21197 t21197 check21197
theorem check21279 : FifthStrict.CornerKernel.rawCheck f21279 t21279 c21279.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21279 : StrictCut c21279 := physical c21279 f21279 t21279 check21279
theorem check21416 : FifthStrict.CornerKernel.rawCheck f21416 t21416 c21416.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21416 : StrictCut c21416 := physical c21416 f21416 t21416 check21416
theorem check21814 : FifthStrict.CornerKernel.rawCheck f21814 t21814 c21814.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21814 : StrictCut c21814 := physical c21814 f21814 t21814 check21814
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19836
  · exact area19918
  · exact area20117
  · exact area20839
  · exact area21197
  · exact area21279
  · exact area21416
  · exact area21814
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0801
