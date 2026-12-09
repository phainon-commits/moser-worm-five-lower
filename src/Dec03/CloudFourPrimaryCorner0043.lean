import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0043
def c2042 : Cut := ⟨2042,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9766444902960725),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f2042 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2042 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c2047 : Cut := ⟨2047,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9057405383386919,-8610882487532389),(-13511717616435472,-12238635570170754),(-10763603109415486,-10210658352926339),(-1359848396685640,0),(-2152720621883098,-1556882141390994)]⟩
def f2047 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t2047 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c2061 : Cut := ⟨2061,[(73100456770960552,75458536021636699),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8395199697058063,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9418152720738551),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f2061 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t2061 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done .done) .done)
def c2075 : Cut := ⟨2075,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9102367160338764),(-1359848396685640,0),(-2152720621883098,-580204144313693)]⟩
def f2075 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩]
def t2075 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c2077 : Cut := ⟨2077,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-13598483966856393,-13258521867684984),(-9687242798473938,-9418152720738551),(-14618370264370623,-14278408165199213),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2445825694271474)]⟩
def f2077 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2077 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c2116 : Cut := ⟨2116,[(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,13835989039397134),(-13598483966856393,-10878787173485114),(12916323731298582,15772962018971271),(-5439393586742557,0),(4305441243766194,7663533372380406)]⟩
def f2116 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩]
def t2116 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c2149 : Cut := ⟨2149,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10057644051986800,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5410200173094030),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2149 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t2149 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done .done) .done)
def c2190 : Cut := ⟨2190,[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-12515248280579715,-9246203485525693),(2719696793371278,4079545190056917),(-4305441243766195,-1918131359885099)]⟩
def f2190 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t2190 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
def cuts : List Cut := [c2042,c2047,c2061,c2075,c2077,c2116,c2149,c2190]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2042,t2042,c2042.box),(f2047,t2047,c2047.box),(f2061,t2061,c2061.box),(f2075,t2075,c2075.box),(f2077,t2077,c2077.box),(f2116,t2116,c2116.box),(f2149,t2149,c2149.box),(f2190,t2190,c2190.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2042 : FifthStrict.CornerKernel.rawCheck f2042 t2042 c2042.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2042 : StrictCut c2042 := physical c2042 f2042 t2042 check2042
theorem check2047 : FifthStrict.CornerKernel.rawCheck f2047 t2047 c2047.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2047 : StrictCut c2047 := physical c2047 f2047 t2047 check2047
theorem check2061 : FifthStrict.CornerKernel.rawCheck f2061 t2061 c2061.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2061 : StrictCut c2061 := physical c2061 f2061 t2061 check2061
theorem check2075 : FifthStrict.CornerKernel.rawCheck f2075 t2075 c2075.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2075 : StrictCut c2075 := physical c2075 f2075 t2075 check2075
theorem check2077 : FifthStrict.CornerKernel.rawCheck f2077 t2077 c2077.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2077 : StrictCut c2077 := physical c2077 f2077 t2077 check2077
theorem check2116 : FifthStrict.CornerKernel.rawCheck f2116 t2116 c2116.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2116 : StrictCut c2116 := physical c2116 f2116 t2116 check2116
theorem check2149 : FifthStrict.CornerKernel.rawCheck f2149 t2149 c2149.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2149 : StrictCut c2149 := physical c2149 f2149 t2149 check2149
theorem check2190 : FifthStrict.CornerKernel.rawCheck f2190 t2190 c2190.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2190 : StrictCut c2190 := physical c2190 f2190 t2190 check2190
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2042
  · exact area2047
  · exact area2061
  · exact area2075
  · exact area2077
  · exact area2116
  · exact area2149
  · exact area2190
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0043
