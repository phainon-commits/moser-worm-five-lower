import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0323
def c12917 : Cut := ⟨12917,[(70742377520284405,71331897332953441),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-8341792409797002),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f12917 : AnnotatedLeaf := [⟨⟨4141344268690838,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18918047287923348,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨15648150339762235,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33350052141551512,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12917 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c12944 : Cut := ⟨12944,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f12944 : AnnotatedLeaf := [⟨⟨4141344268690838,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18918047287923348,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨15648150339762235,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33350052141551512,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12944 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c12945 : Cut := ⟨12945,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12945 : AnnotatedLeaf := [⟨⟨4141344268690838,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18918047287923348,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨15648150339762235,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33350052141551512,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12945 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c12956 : Cut := ⟨12956,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]⟩
def f12956 : AnnotatedLeaf := [⟨⟨26396726918805021,[0, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨231626109615969,[0, 9, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨28907257161988417,[2, 7, 10, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16521983847518526,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t12956 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c13059 : Cut := ⟨13059,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f13059 : AnnotatedLeaf := [⟨⟨8431723313575284,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48112145987995991,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2804079190351047,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12709645546005612,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t13059 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c13081 : Cut := ⟨13081,[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f13081 : AnnotatedLeaf := [⟨⟨21927982414361799,[0, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨21474854431207377,[9, 5, 6, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13309809283579841,[8, 9, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15344947908778917,[2, 10, 1, 11, 7, 8, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t13081 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c13083 : Cut := ⟨13083,[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(4414019067614424,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f13083 : AnnotatedLeaf := [⟨⟨21927982414361799,[0, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨21474854431207377,[9, 5, 6, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13309809283579841,[8, 9, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15344947908778917,[2, 10, 1, 11, 7, 8, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t13083 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c13089 : Cut := ⟨13089,[(16506554754733027,18864634005409174),(0,7074237752028440),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f13089 : AnnotatedLeaf := [⟨⟨7319596559995067,[4, 0, 9, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨19956893026357572,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨13909886249900963,[8, 0, 2, 6, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨30871218201674332,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t13089 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c12917,c12944,c12945,c12956,c13059,c13081,c13083,c13089]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12917,t12917,c12917.box),(f12944,t12944,c12944.box),(f12945,t12945,c12945.box),(f12956,t12956,c12956.box),(f13059,t13059,c13059.box),(f13081,t13081,c13081.box),(f13083,t13083,c13083.box),(f13089,t13089,c13089.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12917 : FifthStrict.CornerKernel.rawCheck f12917 t12917 c12917.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12917 : StrictCut c12917 := physical c12917 f12917 t12917 check12917
theorem check12944 : FifthStrict.CornerKernel.rawCheck f12944 t12944 c12944.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12944 : StrictCut c12944 := physical c12944 f12944 t12944 check12944
theorem check12945 : FifthStrict.CornerKernel.rawCheck f12945 t12945 c12945.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12945 : StrictCut c12945 := physical c12945 f12945 t12945 check12945
theorem check12956 : FifthStrict.CornerKernel.rawCheck f12956 t12956 c12956.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12956 : StrictCut c12956 := physical c12956 f12956 t12956 check12956
theorem check13059 : FifthStrict.CornerKernel.rawCheck f13059 t13059 c13059.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13059 : StrictCut c13059 := physical c13059 f13059 t13059 check13059
theorem check13081 : FifthStrict.CornerKernel.rawCheck f13081 t13081 c13081.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13081 : StrictCut c13081 := physical c13081 f13081 t13081 check13081
theorem check13083 : FifthStrict.CornerKernel.rawCheck f13083 t13083 c13083.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13083 : StrictCut c13083 := physical c13083 f13083 t13083 check13083
theorem check13089 : FifthStrict.CornerKernel.rawCheck f13089 t13089 c13089.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13089 : StrictCut c13089 := physical c13089 f13089 t13089 check13089
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12917
  · exact area12944
  · exact area12945
  · exact area12956
  · exact area13059
  · exact area13081
  · exact area13083
  · exact area13089
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0323
