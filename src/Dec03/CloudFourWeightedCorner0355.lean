import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0355
def c30130 : Cut := ⟨30130,[(9432317002704587,14148475504056880),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-10878787173485114),(8610882487532388,15069044353181679),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30130 : AnnotatedLeaf := [⟨⟨4750317047136205,[8, 0, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32938696594179223,[4, 12, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23053272209555704,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11315308187056802,[4, 0, 6, 10, 1]⟩,.terminal⟩]
def t30130 : CornerProof.Search := (.branch (0,3) (.branch (0,0) .done .done) .done)
def c30133 : Cut := ⟨30133,[(11790396253380733,14148475504056880),(431528502873734856,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]⟩
def f30133 : AnnotatedLeaf := [⟨⟨23399991230384844,[4, 9, 6, 10, 1]⟩,.terminal⟩,⟨⟨257485274273172,[8, 9, 10, 1, 7]⟩,.terminal⟩,⟨⟨34716698920033051,[8, 0, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13683418613236867,[8, 0, 2, 10, 1, 11]⟩,(.rotate 3 .terminal)⟩]
def t30133 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c30169 : Cut := ⟨30169,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-6799241983428197),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f30169 : AnnotatedLeaf := [⟨⟨7423538133504900,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14999062450197608,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3959899571966040,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨45675093882259386,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30169 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c30236 : Cut := ⟨30236,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30236 : AnnotatedLeaf := [⟨⟨10500414764804586,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24787506176330142,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7000336894133528,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨29769336202659678,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t30236 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done .done))
def c30256 : Cut := ⟨30256,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,14148475504056880),(0,1359848396685639),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30256 : AnnotatedLeaf := [⟨⟨3452251732298610,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨37282347169817563,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28824022858654454,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2498972277157306,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t30256 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c30263 : Cut := ⟨30263,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(0,1359848396685639),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30263 : AnnotatedLeaf := [⟨⟨3452251732298610,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨37282347169817563,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28824022858654454,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2498972277157306,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t30263 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c30314 : Cut := ⟨30314,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,10611356628042660),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30314 : AnnotatedLeaf := [⟨⟨1697461893975511,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28326452101071589,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31678785383417956,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨10354894659462878,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30314 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c30336 : Cut := ⟨30336,[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30336 : AnnotatedLeaf := [⟨⟨21810383073607997,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨972356992365578,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9445671813577682,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39829182158376677,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30336 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c30130,c30133,c30169,c30236,c30256,c30263,c30314,c30336]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30130,t30130,c30130.box),(f30133,t30133,c30133.box),(f30169,t30169,c30169.box),(f30236,t30236,c30236.box),(f30256,t30256,c30256.box),(f30263,t30263,c30263.box),(f30314,t30314,c30314.box),(f30336,t30336,c30336.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30130 : FifthStrict.CornerKernel.rawCheck f30130 t30130 c30130.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30130 : StrictCut c30130 := physical c30130 f30130 t30130 check30130
theorem check30133 : FifthStrict.CornerKernel.rawCheck f30133 t30133 c30133.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30133 : StrictCut c30133 := physical c30133 f30133 t30133 check30133
theorem check30169 : FifthStrict.CornerKernel.rawCheck f30169 t30169 c30169.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30169 : StrictCut c30169 := physical c30169 f30169 t30169 check30169
theorem check30236 : FifthStrict.CornerKernel.rawCheck f30236 t30236 c30236.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30236 : StrictCut c30236 := physical c30236 f30236 t30236 check30236
theorem check30256 : FifthStrict.CornerKernel.rawCheck f30256 t30256 c30256.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30256 : StrictCut c30256 := physical c30256 f30256 t30256 check30256
theorem check30263 : FifthStrict.CornerKernel.rawCheck f30263 t30263 c30263.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30263 : StrictCut c30263 := physical c30263 f30263 t30263 check30263
theorem check30314 : FifthStrict.CornerKernel.rawCheck f30314 t30314 c30314.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30314 : StrictCut c30314 := physical c30314 f30314 t30314 check30314
theorem check30336 : FifthStrict.CornerKernel.rawCheck f30336 t30336 c30336.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30336 : StrictCut c30336 := physical c30336 f30336 t30336 check30336
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30130
  · exact area30133
  · exact area30169
  · exact area30236
  · exact area30256
  · exact area30263
  · exact area30314
  · exact area30336
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0355
