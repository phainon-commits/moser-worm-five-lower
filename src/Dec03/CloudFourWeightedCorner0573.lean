import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0573
def c13237 : Cut := ⟨13237,[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,4079545190056917),(0,4305441243766194)]⟩
def f13237 : AnnotatedLeaf := [⟨⟨18638821031188655,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7370975008328968,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23180126528563059,[0, 9, 2, 5, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5362395585304595,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17505275884542656,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t13237 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c13410 : Cut := ⟨13410,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-9518938776799475,-5439393586742557),(-6458161865649292,-2851468155300466),(-5439393586742557,0),(0,1076360310941548)]⟩
def f13410 : AnnotatedLeaf := [⟨⟨27984843317007727,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3294758478723619,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2084923435177585,[2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30199511134123958,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8493557672895045,[2, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t13410 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def c13465 : Cut := ⟨13465,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f13465 : AnnotatedLeaf := [⟨⟨5357706653540670,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9092373573771611,[9, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨8430339960315284,[6, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨15158295696948887,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34018878153351481,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t13465 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c13494 : Cut := ⟨13494,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f13494 : AnnotatedLeaf := [⟨⟨1849273050964861,[4, 6, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨31677535359955371,[4, 6, 2, 7, 10, 1, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26630886069024206,[4, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3799856629188852,[4, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8100042928794642,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t13494 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done (.branch (1,0) .done .done)))
def c13501 : Cut := ⟨13501,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]⟩
def f13501 : AnnotatedLeaf := [⟨⟨1849273050964861,[4, 6, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨31677535359955371,[4, 6, 2, 7, 10, 1, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26630886069024206,[4, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3799856629188852,[4, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8100042928794642,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t13501 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done .done)))
def c13506 : Cut := ⟨13506,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f13506 : AnnotatedLeaf := [⟨⟨17842374118198545,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14389667414251179,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨523656154758895,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16138461554649703,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23163434796069611,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13506 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c15234 : Cut := ⟨15234,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15234 : AnnotatedLeaf := [⟨⟨11464522819005128,[0, 9, 7, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16411627281961469,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29334010768688266,[2, 10, 1, 3, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨12491565543492832,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2355867624780238,[0, 7, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t15234 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)
def c15294 : Cut := ⟨15294,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f15294 : AnnotatedLeaf := [⟨⟨5033511106901335,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29693406191153964,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4196410181847875,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20591390518656901,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12542876039367860,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t15294 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)
def cuts : List Cut := [c13237,c13410,c13465,c13494,c13501,c13506,c15234,c15294]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13237,t13237,c13237.box),(f13410,t13410,c13410.box),(f13465,t13465,c13465.box),(f13494,t13494,c13494.box),(f13501,t13501,c13501.box),(f13506,t13506,c13506.box),(f15234,t15234,c15234.box),(f15294,t15294,c15294.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13237 : FifthStrict.CornerKernel.rawCheck f13237 t13237 c13237.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13237 : StrictCut c13237 := physical c13237 f13237 t13237 check13237
theorem check13410 : FifthStrict.CornerKernel.rawCheck f13410 t13410 c13410.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13410 : StrictCut c13410 := physical c13410 f13410 t13410 check13410
theorem check13465 : FifthStrict.CornerKernel.rawCheck f13465 t13465 c13465.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13465 : StrictCut c13465 := physical c13465 f13465 t13465 check13465
theorem check13494 : FifthStrict.CornerKernel.rawCheck f13494 t13494 c13494.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13494 : StrictCut c13494 := physical c13494 f13494 t13494 check13494
theorem check13501 : FifthStrict.CornerKernel.rawCheck f13501 t13501 c13501.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13501 : StrictCut c13501 := physical c13501 f13501 t13501 check13501
theorem check13506 : FifthStrict.CornerKernel.rawCheck f13506 t13506 c13506.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13506 : StrictCut c13506 := physical c13506 f13506 t13506 check13506
theorem check15234 : FifthStrict.CornerKernel.rawCheck f15234 t15234 c15234.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15234 : StrictCut c15234 := physical c15234 f15234 t15234 check15234
theorem check15294 : FifthStrict.CornerKernel.rawCheck f15294 t15294 c15294.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15294 : StrictCut c15294 := physical c15294 f15294 t15294 check15294
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13237
  · exact area13410
  · exact area13465
  · exact area13494
  · exact area13501
  · exact area13506
  · exact area15234
  · exact area15294
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0573
