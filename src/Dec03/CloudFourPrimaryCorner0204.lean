import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0204
def c2032 : Cut := ⟨2032,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9019766099141206),(-4079545190056918,-2719696793371279),(-2152720621883098,-1430313698039313)]⟩
def f2032 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩]
def t2032 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (2,0) (.branch (2,1) .done .done) .done)))))
def c2033 : Cut := ⟨2033,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8901356737162441),(-2719696793371279,-1359848396685640),(-2152720621883098,-1370998048355112)]⟩
def f2033 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩]
def t2033 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done)))
def c2068 : Cut := ⟨2068,[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(-10758479814479389,-8610882487532389),(-16998104958570491,-16318180760227671),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f2068 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2068 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (2,1) (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done) .done) .done)
def c2088 : Cut := ⟨2088,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-430294084525307),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f2088 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2088 : CornerProof.Search := (.branch (1,1) (.branch (2,1) (.branch (1,0) .done (.branch (2,3) (.branch (0,3) (.branch (0,1) .done .done) .done) .done)) .done) .done)
def c2101 : Cut := ⟨2101,[(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,13994089165323871),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f2101 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 3, 1, 11, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2101 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done)) .done) .done) .done)
def c2125 : Cut := ⟨2125,[(4716158501352293,9432317002704587),(438160600766261519,438602740625763297),(7074237752028440,7958517471031995),(-20397725950284588,-19037877553598949),(9687242798473936,10658181408186117),(-17678029156913310,-16318180760227671),(11735389116433550,12916323731298582),(-6969223033013902,-6799241983428197),(2152720621883097,3229080932824645)]⟩
def f2125 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 6, 1, 4, 8, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t2125 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,1) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)) .done))
def c2262 : Cut := ⟨2262,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9149062643003164,-8879972565267777),(-2719696793371279,-1359848396685640),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f2262 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2262 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)))
def c2285 : Cut := ⟨2285,[(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2285 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2285 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,3) (.branch (2,1) .done (.branch (0,0) .done (.branch (1,0) .done .done))) .done)) .done)
def cuts : List Cut := [c2032,c2033,c2068,c2088,c2101,c2125,c2262,c2285]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2032,t2032,c2032.box),(f2033,t2033,c2033.box),(f2068,t2068,c2068.box),(f2088,t2088,c2088.box),(f2101,t2101,c2101.box),(f2125,t2125,c2125.box),(f2262,t2262,c2262.box),(f2285,t2285,c2285.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2032 : FifthStrict.CornerKernel.rawCheck f2032 t2032 c2032.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2032 : StrictCut c2032 := physical c2032 f2032 t2032 check2032
theorem check2033 : FifthStrict.CornerKernel.rawCheck f2033 t2033 c2033.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2033 : StrictCut c2033 := physical c2033 f2033 t2033 check2033
theorem check2068 : FifthStrict.CornerKernel.rawCheck f2068 t2068 c2068.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2068 : StrictCut c2068 := physical c2068 f2068 t2068 check2068
theorem check2088 : FifthStrict.CornerKernel.rawCheck f2088 t2088 c2088.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2088 : StrictCut c2088 := physical c2088 f2088 t2088 check2088
theorem check2101 : FifthStrict.CornerKernel.rawCheck f2101 t2101 c2101.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2101 : StrictCut c2101 := physical c2101 f2101 t2101 check2101
theorem check2125 : FifthStrict.CornerKernel.rawCheck f2125 t2125 c2125.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2125 : StrictCut c2125 := physical c2125 f2125 t2125 check2125
theorem check2262 : FifthStrict.CornerKernel.rawCheck f2262 t2262 c2262.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2262 : StrictCut c2262 := physical c2262 f2262 t2262 check2262
theorem check2285 : FifthStrict.CornerKernel.rawCheck f2285 t2285 c2285.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2285 : StrictCut c2285 := physical c2285 f2285 t2285 check2285
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2032
  · exact area2033
  · exact area2068
  · exact area2088
  · exact area2101
  · exact area2125
  · exact area2262
  · exact area2285
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0204
