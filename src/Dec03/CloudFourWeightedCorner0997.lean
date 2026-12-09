import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0997
def c9669 : Cut := ⟨9669,[(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f9669 : AnnotatedLeaf := [⟨⟨1493633445602648,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18756539288900721,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11607533303714322,[2, 10, 1, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34518539273910596,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5681348725799647,[4, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t9669 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (2,2) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)))))
def c10957 : Cut := ⟨10957,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f10957 : AnnotatedLeaf := [⟨⟨21931758830681898,[9, 6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨28529782907689762,[4, 0, 9, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨13410987238276928,[9, 6, 2, 7, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨3584080239483951,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨4600984821795394,[9, 6, 2, 7, 10, 1, 3, 4, 0]⟩,.terminal⟩]
def t10957 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (0,0) (.branch (2,1) (.branch (0,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done) .done) .done)) .done)
def c10998 : Cut := ⟨10998,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f10998 : AnnotatedLeaf := [⟨⟨8641728334569120,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13017367009958792,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15982855790381039,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5498471019519339,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28917171883499644,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t10998 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done))) .done)))
def c11246 : Cut := ⟨11246,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12848038352308541),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f11246 : AnnotatedLeaf := [⟨⟨3691185775295533,[5, 9, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19100588177725658,[2, 10, 1, 4, 6, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32352684431318200,[5, 0, 2, 7, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨2914323631377457,[5, 9, 7, 1, 11]⟩,.terminal⟩,⟨⟨13998812022211086,[4, 12, 2, 7, 1]⟩,.terminal⟩]
def t11246 : CornerProof.Search := (.branch (0,0) (.branch (1,1) .done (.branch (1,0) .done .done)) (.branch (1,0) (.branch (1,3) (.branch (2,0) .done (.branch (1,1) .done .done)) .done) .done))
def c12865 : Cut := ⟨12865,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12865 : AnnotatedLeaf := [⟨⟨4078260807628510,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨922374963709503,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨47030523981483653,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15213251805404407,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4813182479701861,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t12865 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done))))
def c13132 : Cut := ⟨13132,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f13132 : AnnotatedLeaf := [⟨⟨427220755654775,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨10821245859175256,[2, 7, 10, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨18583191306390264,[0, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14311815150361688,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27914120966345951,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t13132 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)) .done) .done) .done))
def c13136 : Cut := ⟨13136,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f13136 : AnnotatedLeaf := [⟨⟨3211109624756398,[0, 9, 6, 2, 7, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨21041383687648907,[0, 6, 2, 7, 3, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7188118047447645,[0, 9, 2, 7, 1, 3, 11, 8, 5]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5307875074910847,[0, 9, 6, 2, 10, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩,⟨⟨35309107603164137,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t13136 : CornerProof.Search := (.branch (0,0) (.branch (0,1) (.branch (2,0) .done (.branch (1,1) (.branch (1,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done)) .done) .done)
def c13304 : Cut := ⟨13304,[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6557560993168970),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f13304 : AnnotatedLeaf := [⟨⟨9384397629041858,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2486438435135161,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14239338699841433,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29978644634250220,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15968774639659261,[0, 9, 8, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t13304 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (2,3) (.branch (0,3) .done (.branch (0,2) .done .done)) .done) .done))) .done)
def cuts : List Cut := [c9669,c10957,c10998,c11246,c12865,c13132,c13136,c13304]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9669,t9669,c9669.box),(f10957,t10957,c10957.box),(f10998,t10998,c10998.box),(f11246,t11246,c11246.box),(f12865,t12865,c12865.box),(f13132,t13132,c13132.box),(f13136,t13136,c13136.box),(f13304,t13304,c13304.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9669 : FifthStrict.CornerKernel.rawCheck f9669 t9669 c9669.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9669 : StrictCut c9669 := physical c9669 f9669 t9669 check9669
theorem check10957 : FifthStrict.CornerKernel.rawCheck f10957 t10957 c10957.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10957 : StrictCut c10957 := physical c10957 f10957 t10957 check10957
theorem check10998 : FifthStrict.CornerKernel.rawCheck f10998 t10998 c10998.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10998 : StrictCut c10998 := physical c10998 f10998 t10998 check10998
theorem check11246 : FifthStrict.CornerKernel.rawCheck f11246 t11246 c11246.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11246 : StrictCut c11246 := physical c11246 f11246 t11246 check11246
theorem check12865 : FifthStrict.CornerKernel.rawCheck f12865 t12865 c12865.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12865 : StrictCut c12865 := physical c12865 f12865 t12865 check12865
theorem check13132 : FifthStrict.CornerKernel.rawCheck f13132 t13132 c13132.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13132 : StrictCut c13132 := physical c13132 f13132 t13132 check13132
theorem check13136 : FifthStrict.CornerKernel.rawCheck f13136 t13136 c13136.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13136 : StrictCut c13136 := physical c13136 f13136 t13136 check13136
theorem check13304 : FifthStrict.CornerKernel.rawCheck f13304 t13304 c13304.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13304 : StrictCut c13304 := physical c13304 f13304 t13304 check13304
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9669
  · exact area10957
  · exact area10998
  · exact area11246
  · exact area12865
  · exact area13132
  · exact area13136
  · exact area13304
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0997
