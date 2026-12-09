import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0122
def c27757 : Cut := ⟨27757,[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-3399620991714099),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f27757 : AnnotatedLeaf := [⟨⟨4261023357534146,[0, 9, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨14657162641257725,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12242101000012021,[0, 9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40897307039124042,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27757 : CornerProof.Search := (.branch (0,1) .done .done)
def c27851 : Cut := ⟨27851,[(56593902016227524,75458536021636699),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f27851 : AnnotatedLeaf := [⟨⟨12534261901745720,[0, 7, 8, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨5255399852628666,[0, 7, 8, 10, 11, 1, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨39810319241868216,[0, 7, 8, 10, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨14457613041685333,[0, 2, 10, 11, 1, 6]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t27851 : CornerProof.Search := (.branch (1,0) .done .done)
def c27916 : Cut := ⟨27916,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]⟩
def f27916 : AnnotatedLeaf := [⟨⟨18787319247898235,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨26658106041344816,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨21453127625453061,[2, 3, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5159041123231823,[0, 9, 2, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27916 : CornerProof.Search := (.branch (2,1) .done .done)
def c27962 : Cut := ⟨27962,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-6799241983428197),(-3229080932824647,-2152720621883098),(-3059658892542689,-2719696793371279),(-538180155470775,0)]⟩
def f27962 : AnnotatedLeaf := [⟨⟨9597544928954771,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8066773937627331,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33899623305602990,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20493651865742841,[2, 7, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t27962 : CornerProof.Search := (.branch (2,3) .done .done)
def c27992 : Cut := ⟨27992,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-4079545190056918,-3399620991714099),(-4305441243766195,-3229080932824647),(-9518938776799475,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f27992 : AnnotatedLeaf := [⟨⟨22461385079290265,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13818920540924587,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31841416738709365,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3935871679003717,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t27992 : CornerProof.Search := (.branch (2,3) .done .done)
def c28072 : Cut := ⟨28072,[(11790396253380733,14148475504056880),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-13598483966856393),(11374434613499060,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f28072 : AnnotatedLeaf := [⟨⟨43439162736048359,[4, 0, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5131181927994503,[5, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1415436326886273,[4, 6, 0, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22071813046998799,[2, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t28072 : CornerProof.Search := (.branch (2,3) .done .done)
def c28101 : Cut := ⟨28101,[(9432317002704587,14148475504056880),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-13598483966856393),(12916323731298582,13992684042240130),(-13598483966856393,-12238635570170754),(13356306679918230,17022709474414703),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f28101 : AnnotatedLeaf := [⟨⟨9009993134824631,[4, 12, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4077729875041387,[4, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29841308666837738,[4, 12, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29128562361224178,[5, 0, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t28101 : CornerProof.Search := (.branch (0,3) .done .done)
def c28106 : Cut := ⟨28106,[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(10993224000304567,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f28106 : AnnotatedLeaf := [⟨⟨7826569811613280,[5, 0, 9, 1, 11, 8]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15918492506170118,[9, 2, 10, 1, 8, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3098163240310187,[5, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨45214368479834349,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t28106 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c27757,c27851,c27916,c27962,c27992,c28072,c28101,c28106]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27757,t27757,c27757.box),(f27851,t27851,c27851.box),(f27916,t27916,c27916.box),(f27962,t27962,c27962.box),(f27992,t27992,c27992.box),(f28072,t28072,c28072.box),(f28101,t28101,c28101.box),(f28106,t28106,c28106.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27757 : FifthStrict.CornerKernel.rawCheck f27757 t27757 c27757.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27757 : StrictCut c27757 := physical c27757 f27757 t27757 check27757
theorem check27851 : FifthStrict.CornerKernel.rawCheck f27851 t27851 c27851.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27851 : StrictCut c27851 := physical c27851 f27851 t27851 check27851
theorem check27916 : FifthStrict.CornerKernel.rawCheck f27916 t27916 c27916.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27916 : StrictCut c27916 := physical c27916 f27916 t27916 check27916
theorem check27962 : FifthStrict.CornerKernel.rawCheck f27962 t27962 c27962.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27962 : StrictCut c27962 := physical c27962 f27962 t27962 check27962
theorem check27992 : FifthStrict.CornerKernel.rawCheck f27992 t27992 c27992.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27992 : StrictCut c27992 := physical c27992 f27992 t27992 check27992
theorem check28072 : FifthStrict.CornerKernel.rawCheck f28072 t28072 c28072.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28072 : StrictCut c28072 := physical c28072 f28072 t28072 check28072
theorem check28101 : FifthStrict.CornerKernel.rawCheck f28101 t28101 c28101.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28101 : StrictCut c28101 := physical c28101 f28101 t28101 check28101
theorem check28106 : FifthStrict.CornerKernel.rawCheck f28106 t28106 c28106.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28106 : StrictCut c28106 := physical c28106 f28106 t28106 check28106
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27757
  · exact area27851
  · exact area27916
  · exact area27962
  · exact area27992
  · exact area28072
  · exact area28101
  · exact area28106
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0122
