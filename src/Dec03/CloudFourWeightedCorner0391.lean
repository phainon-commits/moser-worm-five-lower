import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0391
def c21837 : Cut := ⟨21837,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-13506533793120384,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-401406195075502)]⟩
def f21837 : AnnotatedLeaf := [⟨⟨6383925544581958,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28249870139337936,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7053340521806129,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10517636035894129,[6, 2, 7, 10, 1, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19852821796307782,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t21837 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c25810 : Cut := ⟨25810,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f25810 : AnnotatedLeaf := [⟨⟨21854703465959632,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26827177755424539,[4, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5415505995331331,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6822970303766276,[0, 6, 2, 7, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11137236517446156,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t25810 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done .done))
def c25828 : Cut := ⟨25828,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f25828 : AnnotatedLeaf := [⟨⟨35462481975901084,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11214246330554698,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨8359549850926143,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13983254729599515,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨3038061150946493,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t25828 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c25872 : Cut := ⟨25872,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f25872 : AnnotatedLeaf := [⟨⟨10832243083825788,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25094149861831930,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7364294397299549,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25601340207834813,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3165566487135854,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t25872 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done .done) .done)
def c25957 : Cut := ⟨25957,[(0,9432317002704587),(431528502873734856,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,6458161865649291)]⟩
def f25957 : AnnotatedLeaf := [⟨⟨1998050079142645,[0, 6, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8113776465813702,[0, 6, 10, 1, 7, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37871152722887529,[8, 0, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8008853114799775,[8, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨16065761655284283,[8, 9, 6, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t25957 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c26039 : Cut := ⟨26039,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,14148475504056880),(2719696793371278,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26039 : AnnotatedLeaf := [⟨⟨16494142018161370,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5931217434644068,[2, 7, 10, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨14994248498512716,[0, 6, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨9986187418283148,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24651798668326632,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t26039 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c26068 : Cut := ⟨26068,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f26068 : AnnotatedLeaf := [⟨⟨810194834775378,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨4761846766585431,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15400821078965550,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40013900607942218,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11070830749659356,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t26068 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c26145 : Cut := ⟨26145,[(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-15354000432260308,-11096541619788029),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f26145 : AnnotatedLeaf := [⟨⟨26156719358080936,[4, 9, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13554098146253690,[5, 6, 10, 1, 4, 8]⟩,(.cut 3 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11316367577804348,[4, 9, 5, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16324531195990232,[4, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4705877759798728,[4, 5, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26145 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c21837,c25810,c25828,c25872,c25957,c26039,c26068,c26145]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21837,t21837,c21837.box),(f25810,t25810,c25810.box),(f25828,t25828,c25828.box),(f25872,t25872,c25872.box),(f25957,t25957,c25957.box),(f26039,t26039,c26039.box),(f26068,t26068,c26068.box),(f26145,t26145,c26145.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21837 : FifthStrict.CornerKernel.rawCheck f21837 t21837 c21837.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21837 : StrictCut c21837 := physical c21837 f21837 t21837 check21837
theorem check25810 : FifthStrict.CornerKernel.rawCheck f25810 t25810 c25810.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25810 : StrictCut c25810 := physical c25810 f25810 t25810 check25810
theorem check25828 : FifthStrict.CornerKernel.rawCheck f25828 t25828 c25828.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25828 : StrictCut c25828 := physical c25828 f25828 t25828 check25828
theorem check25872 : FifthStrict.CornerKernel.rawCheck f25872 t25872 c25872.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25872 : StrictCut c25872 := physical c25872 f25872 t25872 check25872
theorem check25957 : FifthStrict.CornerKernel.rawCheck f25957 t25957 c25957.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25957 : StrictCut c25957 := physical c25957 f25957 t25957 check25957
theorem check26039 : FifthStrict.CornerKernel.rawCheck f26039 t26039 c26039.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26039 : StrictCut c26039 := physical c26039 f26039 t26039 check26039
theorem check26068 : FifthStrict.CornerKernel.rawCheck f26068 t26068 c26068.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26068 : StrictCut c26068 := physical c26068 f26068 t26068 check26068
theorem check26145 : FifthStrict.CornerKernel.rawCheck f26145 t26145 c26145.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26145 : StrictCut c26145 := physical c26145 f26145 t26145 check26145
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21837
  · exact area25810
  · exact area25828
  · exact area25872
  · exact area25957
  · exact area26039
  · exact area26068
  · exact area26145
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0391
