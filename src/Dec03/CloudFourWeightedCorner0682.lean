import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0682
def c26840 : Cut := ⟨26840,[(61310060517579817,63668139768255964),(311266461089251372,312150740808254927),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f26840 : AnnotatedLeaf := [⟨⟨24562388885068431,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47384894487989850,[0, 9, 7, 10, 1, 3, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨110310664869654,[0, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t26840 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (0,0) .done (.branch (0,3) .done .done))) .done)
def c26944 : Cut := ⟨26944,[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8814072652928358),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f26944 : AnnotatedLeaf := [⟨⟨32236626733510173,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨29533078764835187,[0, 6, 7, 3, 4]⟩,.terminal⟩,⟨⟨10287888539582574,[0, 2, 8, 3, 5]⟩,.terminal⟩]
def t26944 : CornerProof.Search := (.branch (2,0) (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done)
def c27007 : Cut := ⟨27007,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27007 : AnnotatedLeaf := [⟨⟨46842196609603274,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1116324101113329,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24099073327211332,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27007 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (2,3) (.branch (1,0) .done .done) .done) .done) .done)
def c27341 : Cut := ⟨27341,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2690900777353873,-1076360310941549)]⟩
def f27341 : AnnotatedLeaf := [⟨⟨20152956283314520,[6, 2, 10, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨10691372216863896,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨41213265537749519,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t27341 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (2,0) .done (.branch (2,3) .done .done)) .done) .done)
def c27378 : Cut := ⟨27378,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,8159090380113834),(-4305441243766195,0)]⟩
def f27378 : AnnotatedLeaf := [⟨⟨577186084045009,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨4445605225730574,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨67034802728152352,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t27378 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,0) (.branch (1,3) .done .done) .done) .done) .done)
def c27460 : Cut := ⟨27460,[(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-3639696088418195),(-10878787173485114,0),(2152720621883097,4305441243766194)]⟩
def f27460 : AnnotatedLeaf := [⟨⟨2615265739944742,[0, 2, 7, 1, 8, 10]⟩,.terminal⟩,⟨⟨36634730191920032,[10, 0, 2, 1, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨32807598106063161,[2, 7, 1, 10, 11, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t27460 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done))
def c27461 : Cut := ⟨27461,[(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-3639696088418195),(-10878787173485114,0),(2152720621883097,4305441243766194)]⟩
def f27461 : AnnotatedLeaf := [⟨⟨2615265739944742,[0, 2, 7, 1, 8, 10]⟩,.terminal⟩,⟨⟨36634730191920032,[10, 0, 2, 1, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨32807598106063161,[2, 7, 1, 10, 11, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t27461 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done))
def c27508 : Cut := ⟨27508,[(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,19037877553598947),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27508 : AnnotatedLeaf := [⟨⟨5679903311159589,[0, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨34757808463249821,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31619882263518525,[5, 10, 11, 7, 12, 0]⟩,.terminal⟩]
def t27508 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))) .done)
def cuts : List Cut := [c26840,c26944,c27007,c27341,c27378,c27460,c27461,c27508]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26840,t26840,c26840.box),(f26944,t26944,c26944.box),(f27007,t27007,c27007.box),(f27341,t27341,c27341.box),(f27378,t27378,c27378.box),(f27460,t27460,c27460.box),(f27461,t27461,c27461.box),(f27508,t27508,c27508.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26840 : FifthStrict.CornerKernel.rawCheck f26840 t26840 c26840.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26840 : StrictCut c26840 := physical c26840 f26840 t26840 check26840
theorem check26944 : FifthStrict.CornerKernel.rawCheck f26944 t26944 c26944.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26944 : StrictCut c26944 := physical c26944 f26944 t26944 check26944
theorem check27007 : FifthStrict.CornerKernel.rawCheck f27007 t27007 c27007.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27007 : StrictCut c27007 := physical c27007 f27007 t27007 check27007
theorem check27341 : FifthStrict.CornerKernel.rawCheck f27341 t27341 c27341.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27341 : StrictCut c27341 := physical c27341 f27341 t27341 check27341
theorem check27378 : FifthStrict.CornerKernel.rawCheck f27378 t27378 c27378.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27378 : StrictCut c27378 := physical c27378 f27378 t27378 check27378
theorem check27460 : FifthStrict.CornerKernel.rawCheck f27460 t27460 c27460.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27460 : StrictCut c27460 := physical c27460 f27460 t27460 check27460
theorem check27461 : FifthStrict.CornerKernel.rawCheck f27461 t27461 c27461.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27461 : StrictCut c27461 := physical c27461 f27461 t27461 check27461
theorem check27508 : FifthStrict.CornerKernel.rawCheck f27508 t27508 c27508.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27508 : StrictCut c27508 := physical c27508 f27508 t27508 check27508
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26840
  · exact area26944
  · exact area27007
  · exact area27341
  · exact area27378
  · exact area27460
  · exact area27461
  · exact area27508
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0682
