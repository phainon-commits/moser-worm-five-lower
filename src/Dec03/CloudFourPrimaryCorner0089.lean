import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0089
def c1512 : Cut := ⟨1512,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-7803612254326228,-7534522176590841),(-16318180760227671,-14958332363542032),(-9149062643003164,-9014517604135471),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f1512 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t1512 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)
def c1513 : Cut := ⟨1513,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-9616339567092497,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-10082974458018952),(-5439393586742557,-2719696793371279),(-2152720621883098,-1448834661434882)]⟩
def f1513 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t1513 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)
def c1523 : Cut := ⟨1523,[(70742377520284405,75458536021636699),(344426950551884685,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-7803612254326228,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f1523 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t1523 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) .done .done)))
def c1530 : Cut := ⟨1530,[(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(-8156496667016440,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]⟩
def f1530 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t1530 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (0,1) .done .done) .done) .done)
def c1534 : Cut := ⟨1534,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5779355685913967,-5439393586742557),(-2152720621883098,0)]⟩
def f1534 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t1534 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))
def c2027 : Cut := ⟨2027,[(73100456770960552,73689976583629588),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-2889677842956984,-2719696793371279),(-2690900777353873,-2152720621883098)]⟩
def f2027 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t2027 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)
def c2034 : Cut := ⟨2034,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3621691057395939,-2457723123623076)]⟩
def f2034 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩]
def t2034 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))
def c2055 : Cut := ⟨2055,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-12918559768513574,-12238635570170754),(-8610882487532389,-8476337448664696),(-13598483966856393,-12238635570170754),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f2055 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2055 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)
def cuts : List Cut := [c1512,c1513,c1523,c1530,c1534,c2027,c2034,c2055]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1512,t1512,c1512.box),(f1513,t1513,c1513.box),(f1523,t1523,c1523.box),(f1530,t1530,c1530.box),(f1534,t1534,c1534.box),(f2027,t2027,c2027.box),(f2034,t2034,c2034.box),(f2055,t2055,c2055.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1512 : FifthStrict.CornerKernel.rawCheck f1512 t1512 c1512.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1512 : StrictCut c1512 := physical c1512 f1512 t1512 check1512
theorem check1513 : FifthStrict.CornerKernel.rawCheck f1513 t1513 c1513.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1513 : StrictCut c1513 := physical c1513 f1513 t1513 check1513
theorem check1523 : FifthStrict.CornerKernel.rawCheck f1523 t1523 c1523.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1523 : StrictCut c1523 := physical c1523 f1523 t1523 check1523
theorem check1530 : FifthStrict.CornerKernel.rawCheck f1530 t1530 c1530.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1530 : StrictCut c1530 := physical c1530 f1530 t1530 check1530
theorem check1534 : FifthStrict.CornerKernel.rawCheck f1534 t1534 c1534.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1534 : StrictCut c1534 := physical c1534 f1534 t1534 check1534
theorem check2027 : FifthStrict.CornerKernel.rawCheck f2027 t2027 c2027.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2027 : StrictCut c2027 := physical c2027 f2027 t2027 check2027
theorem check2034 : FifthStrict.CornerKernel.rawCheck f2034 t2034 c2034.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2034 : StrictCut c2034 := physical c2034 f2034 t2034 check2034
theorem check2055 : FifthStrict.CornerKernel.rawCheck f2055 t2055 c2055.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2055 : StrictCut c2055 := physical c2055 f2055 t2055 check2055
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1512
  · exact area1513
  · exact area1523
  · exact area1530
  · exact area1534
  · exact area2027
  · exact area2034
  · exact area2055
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0089
