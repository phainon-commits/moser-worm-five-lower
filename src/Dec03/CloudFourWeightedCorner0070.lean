import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0070
def c29126 : Cut := ⟨29126,[(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-19037877553598949,-13598483966856393),(8781764910065513,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f29126 : AnnotatedLeaf := [⟨⟨12869367688374142,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22680658932021065,[2, 8, 5, 1, 11, 6, 4, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36507567417532727,[2, 10, 1, 6, 4, 7, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t29126 : CornerProof.Search := (.branch (2,3) .done .done)
def c29144 : Cut := ⟨29144,[(61310060517579817,63668139768255964),(152096111668611465,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-19037877553598949,-10878787173485114),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f29144 : AnnotatedLeaf := [⟨⟨13642611663514636,[4, 0, 9, 8, 10, 1, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19314056133718572,[4, 0, 7, 2, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39100926240694726,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t29144 : CornerProof.Search := (.branch (1,0) .done .done)
def c29183 : Cut := ⟨29183,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(157148965685436,4305441243766194)]⟩
def f29183 : AnnotatedLeaf := [⟨⟨12749741345689670,[2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21768549727348519,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37539302964889745,[2, 3, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩]
def t29183 : CornerProof.Search := (.branch (1,3) .done .done)
def c29226 : Cut := ⟨29226,[(0,2358079250676146),(120262041784483484,122030601222490594),(5305678314021330,10611356628042660),(-679924198342820,0),(8610882487532388,9149062643003162),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29226 : AnnotatedLeaf := [⟨⟨8465337380095106,[4, 12, 0, 2, 3, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨35401913065139462,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨28190343592693366,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29226 : CornerProof.Search := (.branch (1,1) .done .done)
def c29236 : Cut := ⟨29236,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29236 : AnnotatedLeaf := [⟨⟨40259120959134195,[4, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13942650851819895,[4, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17855822226973844,[0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29236 : CornerProof.Search := (.branch (1,0) .done .done)
def c29243 : Cut := ⟨29243,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]⟩
def f29243 : AnnotatedLeaf := [⟨⟨26104880548469298,[4, 0, 2, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15573637094977088,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30379076394481548,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t29243 : CornerProof.Search := (.branch (2,3) .done .done)
def c29262 : Cut := ⟨29262,[(14148475504056880,16506554754733027),(120262041784483484,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-13598483966856393),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f29262 : AnnotatedLeaf := [⟨⟨29001683811116321,[4, 9, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3535792712752799,[4, 7, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨39520117514058814,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t29262 : CornerProof.Search := (.branch (2,1) .done .done)
def c29343 : Cut := ⟨29343,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]⟩
def f29343 : AnnotatedLeaf := [⟨⟨19936931003095732,[0, 9, 8, 5, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18175558344966759,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨33945104689865444,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t29343 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c29126,c29144,c29183,c29226,c29236,c29243,c29262,c29343]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29126,t29126,c29126.box),(f29144,t29144,c29144.box),(f29183,t29183,c29183.box),(f29226,t29226,c29226.box),(f29236,t29236,c29236.box),(f29243,t29243,c29243.box),(f29262,t29262,c29262.box),(f29343,t29343,c29343.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29126 : FifthStrict.CornerKernel.rawCheck f29126 t29126 c29126.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29126 : StrictCut c29126 := physical c29126 f29126 t29126 check29126
theorem check29144 : FifthStrict.CornerKernel.rawCheck f29144 t29144 c29144.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29144 : StrictCut c29144 := physical c29144 f29144 t29144 check29144
theorem check29183 : FifthStrict.CornerKernel.rawCheck f29183 t29183 c29183.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29183 : StrictCut c29183 := physical c29183 f29183 t29183 check29183
theorem check29226 : FifthStrict.CornerKernel.rawCheck f29226 t29226 c29226.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29226 : StrictCut c29226 := physical c29226 f29226 t29226 check29226
theorem check29236 : FifthStrict.CornerKernel.rawCheck f29236 t29236 c29236.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29236 : StrictCut c29236 := physical c29236 f29236 t29236 check29236
theorem check29243 : FifthStrict.CornerKernel.rawCheck f29243 t29243 c29243.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29243 : StrictCut c29243 := physical c29243 f29243 t29243 check29243
theorem check29262 : FifthStrict.CornerKernel.rawCheck f29262 t29262 c29262.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29262 : StrictCut c29262 := physical c29262 f29262 t29262 check29262
theorem check29343 : FifthStrict.CornerKernel.rawCheck f29343 t29343 c29343.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29343 : StrictCut c29343 := physical c29343 f29343 t29343 check29343
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29126
  · exact area29144
  · exact area29183
  · exact area29226
  · exact area29236
  · exact area29243
  · exact area29262
  · exact area29343
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0070
