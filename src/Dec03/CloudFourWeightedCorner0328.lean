import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0328
def c15799 : Cut := ⟨15799,[(0,9432317002704587),(316572139403272702,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]⟩
def f15799 : AnnotatedLeaf := [⟨⟨14868045459220402,[5, 12, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14751586912485026,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7461099019088299,[2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34976862647134208,[5, 9, 0, 7, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩]
def t15799 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done .done) .done)
def c15832 : Cut := ⟨15832,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-4139403973856180,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f15832 : AnnotatedLeaf := [⟨⟨15549919482014693,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6802199839577061,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21246034532533620,[2, 1, 8, 4, 12, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28459440183802560,[4, 0, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t15832 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def c15833 : Cut := ⟨15833,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f15833 : AnnotatedLeaf := [⟨⟨10757857813327653,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17725614442777684,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15435455345367098,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28138666436455499,[2, 1, 8, 4, 12, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t15833 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def c15843 : Cut := ⟨15843,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1076360310941548,1614540466412322),(-16318180760227671,-13598483966856393),(-2789201026564473,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f15843 : AnnotatedLeaf := [⟨⟨9191527615130066,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14630900948249325,[9, 6, 2, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19462427835783470,[4, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨28772737638765073,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t15843 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done .done))
def c15861 : Cut := ⟨15861,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2728469445157425),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f15861 : AnnotatedLeaf := [⟨⟨26127124871863994,[0, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5610592918574260,[0, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38421748363939885,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1898127883549794,[2, 1, 3, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩]
def t15861 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c15896 : Cut := ⟨15896,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15896 : AnnotatedLeaf := [⟨⟨7610026285351601,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6766250305911539,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨23460700545995332,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34220616900669461,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15896 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c16076 : Cut := ⟨16076,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f16076 : AnnotatedLeaf := [⟨⟨4093625419982288,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨23755940661139113,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5362375542568682,[6, 2, 7, 10, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨38845652414237851,[0, 9, 6, 2, 7, 10, 1, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t16076 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) .done .done))
def c16117 : Cut := ⟨16117,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16117 : AnnotatedLeaf := [⟨⟨21204850209629174,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨18844133615534058,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5403509259796129,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨26605100952968573,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t16117 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c15799,c15832,c15833,c15843,c15861,c15896,c16076,c16117]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15799,t15799,c15799.box),(f15832,t15832,c15832.box),(f15833,t15833,c15833.box),(f15843,t15843,c15843.box),(f15861,t15861,c15861.box),(f15896,t15896,c15896.box),(f16076,t16076,c16076.box),(f16117,t16117,c16117.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15799 : FifthStrict.CornerKernel.rawCheck f15799 t15799 c15799.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15799 : StrictCut c15799 := physical c15799 f15799 t15799 check15799
theorem check15832 : FifthStrict.CornerKernel.rawCheck f15832 t15832 c15832.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15832 : StrictCut c15832 := physical c15832 f15832 t15832 check15832
theorem check15833 : FifthStrict.CornerKernel.rawCheck f15833 t15833 c15833.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15833 : StrictCut c15833 := physical c15833 f15833 t15833 check15833
theorem check15843 : FifthStrict.CornerKernel.rawCheck f15843 t15843 c15843.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15843 : StrictCut c15843 := physical c15843 f15843 t15843 check15843
theorem check15861 : FifthStrict.CornerKernel.rawCheck f15861 t15861 c15861.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15861 : StrictCut c15861 := physical c15861 f15861 t15861 check15861
theorem check15896 : FifthStrict.CornerKernel.rawCheck f15896 t15896 c15896.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15896 : StrictCut c15896 := physical c15896 f15896 t15896 check15896
theorem check16076 : FifthStrict.CornerKernel.rawCheck f16076 t16076 c16076.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16076 : StrictCut c16076 := physical c16076 f16076 t16076 check16076
theorem check16117 : FifthStrict.CornerKernel.rawCheck f16117 t16117 c16117.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16117 : StrictCut c16117 := physical c16117 f16117 t16117 check16117
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15799
  · exact area15832
  · exact area15833
  · exact area15843
  · exact area15861
  · exact area15896
  · exact area16076
  · exact area16117
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0328
