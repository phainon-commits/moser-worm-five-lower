import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0011
def c11198 : Cut := ⟨11198,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11198 : AnnotatedLeaf := [⟨⟨7709436293567980,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨64348157744359955,[5, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t11198 : CornerProof.Search := (.branch (0,1) .done .done)
def c11271 : Cut := ⟨11271,[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12136213086149227),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f11271 : AnnotatedLeaf := [⟨⟨25541302036655193,[4, 0, 9, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46516292001272742,[5, 0, 2, 7, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩]
def t11271 : CornerProof.Search := (.branch (1,0) .done .done)
def c11303 : Cut := ⟨11303,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11303 : AnnotatedLeaf := [⟨⟨39232303774915830,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32825290263012105,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t11303 : CornerProof.Search := (.branch (1,1) .done .done)
def c11682 : Cut := ⟨11682,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f11682 : AnnotatedLeaf := [⟨⟨36620713116382210,[2, 7, 10, 1, 5, 12, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨35436880921545725,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t11682 : CornerProof.Search := (.branch (2,1) .done .done)
def c11791 : Cut := ⟨11791,[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(6996342021120065,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2637737405048628,4305441243766194)]⟩
def f11791 : AnnotatedLeaf := [⟨⟨17964782028128070,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨54092812009799865,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t11791 : CornerProof.Search := (.branch (1,1) .done .done)
def c12085 : Cut := ⟨12085,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f12085 : AnnotatedLeaf := [⟨⟨37624153015654820,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34433441022273115,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t12085 : CornerProof.Search := (.branch (2,1) .done .done)
def c12671 : Cut := ⟨12671,[(56593902016227524,58951981266903670),(311266461089251372,339563412097365133),(0,14148475504056880),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,0)]⟩
def f12671 : AnnotatedLeaf := [⟨⟨43445991418062551,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨28611602619865384,[0, 2, 1, 11, 4]⟩,.terminal⟩]
def t12671 : CornerProof.Search := (.branch (0,0) .done .done)
def c12768 : Cut := ⟨12768,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12768 : AnnotatedLeaf := [⟨⟨13530963839515031,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨58526630198412904,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12768 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c11198,c11271,c11303,c11682,c11791,c12085,c12671,c12768]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11198,t11198,c11198.box),(f11271,t11271,c11271.box),(f11303,t11303,c11303.box),(f11682,t11682,c11682.box),(f11791,t11791,c11791.box),(f12085,t12085,c12085.box),(f12671,t12671,c12671.box),(f12768,t12768,c12768.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11198 : FifthStrict.CornerKernel.rawCheck f11198 t11198 c11198.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11198 : StrictCut c11198 := physical c11198 f11198 t11198 check11198
theorem check11271 : FifthStrict.CornerKernel.rawCheck f11271 t11271 c11271.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11271 : StrictCut c11271 := physical c11271 f11271 t11271 check11271
theorem check11303 : FifthStrict.CornerKernel.rawCheck f11303 t11303 c11303.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11303 : StrictCut c11303 := physical c11303 f11303 t11303 check11303
theorem check11682 : FifthStrict.CornerKernel.rawCheck f11682 t11682 c11682.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11682 : StrictCut c11682 := physical c11682 f11682 t11682 check11682
theorem check11791 : FifthStrict.CornerKernel.rawCheck f11791 t11791 c11791.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11791 : StrictCut c11791 := physical c11791 f11791 t11791 check11791
theorem check12085 : FifthStrict.CornerKernel.rawCheck f12085 t12085 c12085.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12085 : StrictCut c12085 := physical c12085 f12085 t12085 check12085
theorem check12671 : FifthStrict.CornerKernel.rawCheck f12671 t12671 c12671.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12671 : StrictCut c12671 := physical c12671 f12671 t12671 check12671
theorem check12768 : FifthStrict.CornerKernel.rawCheck f12768 t12768 c12768.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12768 : StrictCut c12768 := physical c12768 f12768 t12768 check12768
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11198
  · exact area11271
  · exact area11303
  · exact area11682
  · exact area11791
  · exact area12085
  · exact area12671
  · exact area12768
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0011
