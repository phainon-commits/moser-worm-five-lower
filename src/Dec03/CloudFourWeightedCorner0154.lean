import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0154
def c12380 : Cut := ⟨12380,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12380 : AnnotatedLeaf := [⟨⟨832587885876757,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7706872059733419,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18237784923515095,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3034977593359805,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨42245371575442857,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12380 : CornerProof.Search := (.branch (1,3) .done .done)
def c12382 : Cut := ⟨12382,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12382 : AnnotatedLeaf := [⟨⟨30862546389333461,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9157651547924513,[9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12005264477828763,[0, 6, 2, 1, 3, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨15533883352691928,[0, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨4498248270149269,[9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t12382 : CornerProof.Search := (.branch (2,0) .done .done)
def c12531 : Cut := ⟨12531,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f12531 : AnnotatedLeaf := [⟨⟨5896269573593267,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5018283963153323,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8268607402642755,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15413141054048590,[9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨37461292044489998,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t12531 : CornerProof.Search := (.branch (1,0) .done .done)
def c12541 : Cut := ⟨12541,[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f12541 : AnnotatedLeaf := [⟨⟨12600820577210652,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26882657347088017,[4, 0, 9, 2, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨2283338632245453,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10074963032731184,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20215814448652628,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t12541 : CornerProof.Search := (.branch (1,0) .done .done)
def c12548 : Cut := ⟨12548,[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f12548 : AnnotatedLeaf := [⟨⟨12600820577210652,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26882657347088017,[4, 0, 9, 2, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨2283338632245453,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10074963032731184,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20215814448652628,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t12548 : CornerProof.Search := (.branch (1,0) .done .done)
def c12614 : Cut := ⟨12614,[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f12614 : AnnotatedLeaf := [⟨⟨21085804405212926,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4872048269072167,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21825175056526895,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10593485300606182,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13681081006509763,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12614 : CornerProof.Search := (.branch (1,3) .done .done)
def c12681 : Cut := ⟨12681,[(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f12681 : AnnotatedLeaf := [⟨⟨17300469161576763,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8207762330525099,[0, 9, 7, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨25905719483443958,[0, 9, 2, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8583229881417175,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12060413180964939,[0, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t12681 : CornerProof.Search := (.branch (0,3) .done .done)
def c12709 : Cut := ⟨12709,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(1076360310941548,2152720621883097)]⟩
def f12709 : AnnotatedLeaf := [⟨⟨9641110013561380,[0, 2, 12, 1, 9, 8, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16302420971778040,[0, 6, 2, 12, 1, 9, 8, 5, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨14667259207219131,[0, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12056737306920282,[0, 6, 2, 7, 1, 9, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19390066538449100,[0, 6, 2, 7, 12, 1, 9, 3, 4, 10]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12709 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c12380,c12382,c12531,c12541,c12548,c12614,c12681,c12709]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12380,t12380,c12380.box),(f12382,t12382,c12382.box),(f12531,t12531,c12531.box),(f12541,t12541,c12541.box),(f12548,t12548,c12548.box),(f12614,t12614,c12614.box),(f12681,t12681,c12681.box),(f12709,t12709,c12709.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12380 : FifthStrict.CornerKernel.rawCheck f12380 t12380 c12380.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12380 : StrictCut c12380 := physical c12380 f12380 t12380 check12380
theorem check12382 : FifthStrict.CornerKernel.rawCheck f12382 t12382 c12382.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12382 : StrictCut c12382 := physical c12382 f12382 t12382 check12382
theorem check12531 : FifthStrict.CornerKernel.rawCheck f12531 t12531 c12531.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12531 : StrictCut c12531 := physical c12531 f12531 t12531 check12531
theorem check12541 : FifthStrict.CornerKernel.rawCheck f12541 t12541 c12541.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12541 : StrictCut c12541 := physical c12541 f12541 t12541 check12541
theorem check12548 : FifthStrict.CornerKernel.rawCheck f12548 t12548 c12548.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12548 : StrictCut c12548 := physical c12548 f12548 t12548 check12548
theorem check12614 : FifthStrict.CornerKernel.rawCheck f12614 t12614 c12614.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12614 : StrictCut c12614 := physical c12614 f12614 t12614 check12614
theorem check12681 : FifthStrict.CornerKernel.rawCheck f12681 t12681 c12681.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12681 : StrictCut c12681 := physical c12681 f12681 t12681 check12681
theorem check12709 : FifthStrict.CornerKernel.rawCheck f12709 t12709 c12709.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12709 : StrictCut c12709 := physical c12709 f12709 t12709 check12709
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12380
  · exact area12382
  · exact area12531
  · exact area12541
  · exact area12548
  · exact area12614
  · exact area12681
  · exact area12709
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0154
