import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0294
def c30601 : Cut := ⟨30601,[(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]⟩
def f30601 : AnnotatedLeaf := [⟨⟨37969576945346316,[0, 8, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨8330507542052315,[0, 8, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25757509550529303,[0, 5, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t30601 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c30710 : Cut := ⟨30710,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-8159090380113836,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
def f30710 : AnnotatedLeaf := [⟨⟨12569120063661063,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42958831108548411,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16529642865718461,[4, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30710 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done .done))
def c30769 : Cut := ⟨30769,[(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30769 : AnnotatedLeaf := [⟨⟨18084390284356438,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16935928784532569,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨37037274969038928,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30769 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
def c30785 : Cut := ⟨30785,[(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30785 : AnnotatedLeaf := [⟨⟨22166435908955269,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26807578567422203,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23083579561550463,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t30785 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def c30787 : Cut := ⟨30787,[(14148475504056880,18864634005409174),(141484755040568805,143253314478575915),(0,7074237752028440),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30787 : AnnotatedLeaf := [⟨⟨22495390499068644,[0, 8, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21482050895181539,[0, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28080152643677752,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30787 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done .done) .done)
def c31162 : Cut := ⟨31162,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f31162 : AnnotatedLeaf := [⟨⟨24434132900487843,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨41628334891890188,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨5995126245549903,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t31162 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c31232 : Cut := ⟨31232,[(56593902016227524,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31232 : AnnotatedLeaf := [⟨⟨34283129241397967,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17068558208291561,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20705906588238407,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t31232 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done .done))
def c31318 : Cut := ⟨31318,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31318 : AnnotatedLeaf := [⟨⟨25759995897811582,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13931891355993340,[0, 9, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨32365706784123013,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t31318 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c30601,c30710,c30769,c30785,c30787,c31162,c31232,c31318]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30601,t30601,c30601.box),(f30710,t30710,c30710.box),(f30769,t30769,c30769.box),(f30785,t30785,c30785.box),(f30787,t30787,c30787.box),(f31162,t31162,c31162.box),(f31232,t31232,c31232.box),(f31318,t31318,c31318.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30601 : FifthStrict.CornerKernel.rawCheck f30601 t30601 c30601.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30601 : StrictCut c30601 := physical c30601 f30601 t30601 check30601
theorem check30710 : FifthStrict.CornerKernel.rawCheck f30710 t30710 c30710.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30710 : StrictCut c30710 := physical c30710 f30710 t30710 check30710
theorem check30769 : FifthStrict.CornerKernel.rawCheck f30769 t30769 c30769.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30769 : StrictCut c30769 := physical c30769 f30769 t30769 check30769
theorem check30785 : FifthStrict.CornerKernel.rawCheck f30785 t30785 c30785.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30785 : StrictCut c30785 := physical c30785 f30785 t30785 check30785
theorem check30787 : FifthStrict.CornerKernel.rawCheck f30787 t30787 c30787.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30787 : StrictCut c30787 := physical c30787 f30787 t30787 check30787
theorem check31162 : FifthStrict.CornerKernel.rawCheck f31162 t31162 c31162.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31162 : StrictCut c31162 := physical c31162 f31162 t31162 check31162
theorem check31232 : FifthStrict.CornerKernel.rawCheck f31232 t31232 c31232.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31232 : StrictCut c31232 := physical c31232 f31232 t31232 check31232
theorem check31318 : FifthStrict.CornerKernel.rawCheck f31318 t31318 c31318.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31318 : StrictCut c31318 := physical c31318 f31318 t31318 check31318
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30601
  · exact area30710
  · exact area30769
  · exact area30785
  · exact area30787
  · exact area31162
  · exact area31232
  · exact area31318
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0294
