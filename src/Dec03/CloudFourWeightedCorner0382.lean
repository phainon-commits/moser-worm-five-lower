import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0382
def c16122 : Cut := ⟨16122,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16122 : AnnotatedLeaf := [⟨⟨11753060520795412,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8774993657953769,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18408222516282439,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6003765452667019,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27117551890229296,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16122 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c16202 : Cut := ⟨16202,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-9518938776799475),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16202 : AnnotatedLeaf := [⟨⟨7020073043815025,[2, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4644508977732113,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23962441344238756,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16433762670707743,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19996808001434296,[2, 7, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t16202 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c16415 : Cut := ⟨16415,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f16415 : AnnotatedLeaf := [⟨⟨11473171387614342,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21900140368831860,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5052295219596819,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨7177564564282445,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨26454422497602467,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16415 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c16586 : Cut := ⟨16586,[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2690900777353871,3229080932824645),(-8159090380113836,-5439393586742557),(80149661848387,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16586 : AnnotatedLeaf := [⟨⟨7680024041006361,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28712933827654002,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9498176209739776,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20015278648632418,[0, 2, 10, 1, 11, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6151181310895376,[9, 2, 10, 1, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t16586 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c16621 : Cut := ⟨16621,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3767261088295421),(-5439393586742557,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]⟩
def f16621 : AnnotatedLeaf := [⟨⟨1137504710304838,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨12293864869725859,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10145516054130637,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28291341850530279,[0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20189366553236321,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16621 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c16630 : Cut := ⟨16630,[(56593902016227524,61310060517579817),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16630 : AnnotatedLeaf := [⟨⟨9100337442029903,[0, 9, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨664226901841,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30420479390979049,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5813994645066326,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26722118332950815,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t16630 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done .done))
def c16687 : Cut := ⟨16687,[(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f16687 : AnnotatedLeaf := [⟨⟨5678561676496100,[0, 6, 2, 7, 12, 1, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9959601552790072,[0, 2, 7, 12, 1, 9, 8, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4267824297374634,[0, 2, 7, 12, 1, 5, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27168935584076990,[0, 6, 2, 12, 1, 9, 5, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24982670927190138,[0, 6, 2, 7, 1, 3, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16687 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done .done))
def c16696 : Cut := ⟨16696,[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f16696 : AnnotatedLeaf := [⟨⟨10914119461800106,[0, 6, 2, 7, 1, 9, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3779696355528921,[0, 6, 2, 1, 9, 4, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18830572899583412,[0, 2, 7, 1, 3, 5, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23029660088910980,[0, 6, 2, 12, 1, 3, 4, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15503545232104515,[4, 0, 2, 1, 9, 8]⟩,(.rotate 2 .terminal)⟩]
def t16696 : CornerProof.Search := (.branch (0,3) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c16122,c16202,c16415,c16586,c16621,c16630,c16687,c16696]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16122,t16122,c16122.box),(f16202,t16202,c16202.box),(f16415,t16415,c16415.box),(f16586,t16586,c16586.box),(f16621,t16621,c16621.box),(f16630,t16630,c16630.box),(f16687,t16687,c16687.box),(f16696,t16696,c16696.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16122 : FifthStrict.CornerKernel.rawCheck f16122 t16122 c16122.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16122 : StrictCut c16122 := physical c16122 f16122 t16122 check16122
theorem check16202 : FifthStrict.CornerKernel.rawCheck f16202 t16202 c16202.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16202 : StrictCut c16202 := physical c16202 f16202 t16202 check16202
theorem check16415 : FifthStrict.CornerKernel.rawCheck f16415 t16415 c16415.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16415 : StrictCut c16415 := physical c16415 f16415 t16415 check16415
theorem check16586 : FifthStrict.CornerKernel.rawCheck f16586 t16586 c16586.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16586 : StrictCut c16586 := physical c16586 f16586 t16586 check16586
theorem check16621 : FifthStrict.CornerKernel.rawCheck f16621 t16621 c16621.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16621 : StrictCut c16621 := physical c16621 f16621 t16621 check16621
theorem check16630 : FifthStrict.CornerKernel.rawCheck f16630 t16630 c16630.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16630 : StrictCut c16630 := physical c16630 f16630 t16630 check16630
theorem check16687 : FifthStrict.CornerKernel.rawCheck f16687 t16687 c16687.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16687 : StrictCut c16687 := physical c16687 f16687 t16687 check16687
theorem check16696 : FifthStrict.CornerKernel.rawCheck f16696 t16696 c16696.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16696 : StrictCut c16696 := physical c16696 f16696 t16696 check16696
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16122
  · exact area16202
  · exact area16415
  · exact area16586
  · exact area16621
  · exact area16630
  · exact area16687
  · exact area16696
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0382
