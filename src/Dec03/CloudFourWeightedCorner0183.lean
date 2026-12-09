import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0183
def c32584 : Cut := ⟨32584,[(9432317002704587,14148475504056880),(130873398412526144,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f32584 : AnnotatedLeaf := [⟨⟨4117176295765705,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨29096464767434110,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12719303137104139,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨4790544856332541,[0, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21334104981291438,[0, 9, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t32584 : CornerProof.Search := (.branch (1,0) .done .done)
def c32702 : Cut := ⟨32702,[(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,10611356628042660),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32702 : AnnotatedLeaf := [⟨⟨24699645415170974,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨721000359608162,[8, 1, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨25709456718966012,[0, 2, 10, 1, 3, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18543909199641273,[2, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2383582344541512,[0, 9, 2, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t32702 : CornerProof.Search := (.branch (0,3) .done .done)
def c32791 : Cut := ⟨32791,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-680550829194971),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32791 : AnnotatedLeaf := [⟨⟨2874117154143280,[4, 0, 9, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨278371960538600,[4, 0, 9, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7528280043392116,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29124344066740166,[0, 6, 2, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32252480813113771,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t32791 : CornerProof.Search := (.branch (1,0) .done .done)
def c32904 : Cut := ⟨32904,[(14148475504056880,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,21222713256085320),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f32904 : AnnotatedLeaf := [⟨⟨5989992652372985,[5, 12, 2, 1, 11]⟩,.terminal⟩,⟨⟨16182259529400242,[5, 12, 2, 7, 1]⟩,.terminal⟩,⟨⟨19776569781925679,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16417882961987872,[5, 9, 7, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13690889112241155,[5, 6, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32904 : CornerProof.Search := (.branch (1,3) .done .done)
def c32937 : Cut := ⟨32937,[(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,2152720621883097)]⟩
def f32937 : AnnotatedLeaf := [⟨⟨5521207130494873,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2331868338682748,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12320994914169109,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12413937320975020,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39469586333606183,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t32937 : CornerProof.Search := (.branch (1,3) .done .done)
def c32974 : Cut := ⟨32974,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f32974 : AnnotatedLeaf := [⟨⟨14998129721702251,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19722380073586174,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨24053309669299722,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11284211216662365,[2, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1999563356677422,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t32974 : CornerProof.Search := (.branch (2,1) .done .done)
def c32983 : Cut := ⟨32983,[(60131020892241743,61310060517579817),(330720614907329582,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f32983 : AnnotatedLeaf := [⟨⟨30217132067970482,[0, 9, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8815267367837507,[0, 9, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10296036874086089,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13091281731350492,[0, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9637875996683364,[0, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32983 : CornerProof.Search := (.branch (2,0) .done .done)
def c33046 : Cut := ⟨33046,[(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33046 : AnnotatedLeaf := [⟨⟨4810634652854869,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17168331801959124,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9787573260608983,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25188225781461426,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15102828541043533,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t33046 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c32584,c32702,c32791,c32904,c32937,c32974,c32983,c33046]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32584,t32584,c32584.box),(f32702,t32702,c32702.box),(f32791,t32791,c32791.box),(f32904,t32904,c32904.box),(f32937,t32937,c32937.box),(f32974,t32974,c32974.box),(f32983,t32983,c32983.box),(f33046,t33046,c33046.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32584 : FifthStrict.CornerKernel.rawCheck f32584 t32584 c32584.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32584 : StrictCut c32584 := physical c32584 f32584 t32584 check32584
theorem check32702 : FifthStrict.CornerKernel.rawCheck f32702 t32702 c32702.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32702 : StrictCut c32702 := physical c32702 f32702 t32702 check32702
theorem check32791 : FifthStrict.CornerKernel.rawCheck f32791 t32791 c32791.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32791 : StrictCut c32791 := physical c32791 f32791 t32791 check32791
theorem check32904 : FifthStrict.CornerKernel.rawCheck f32904 t32904 c32904.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32904 : StrictCut c32904 := physical c32904 f32904 t32904 check32904
theorem check32937 : FifthStrict.CornerKernel.rawCheck f32937 t32937 c32937.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32937 : StrictCut c32937 := physical c32937 f32937 t32937 check32937
theorem check32974 : FifthStrict.CornerKernel.rawCheck f32974 t32974 c32974.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32974 : StrictCut c32974 := physical c32974 f32974 t32974 check32974
theorem check32983 : FifthStrict.CornerKernel.rawCheck f32983 t32983 c32983.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32983 : StrictCut c32983 := physical c32983 f32983 t32983 check32983
theorem check33046 : FifthStrict.CornerKernel.rawCheck f33046 t33046 c33046.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33046 : StrictCut c33046 := physical c33046 f33046 t33046 check33046
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32584
  · exact area32702
  · exact area32791
  · exact area32904
  · exact area32937
  · exact area32974
  · exact area32983
  · exact area33046
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0183
