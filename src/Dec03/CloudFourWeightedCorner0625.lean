import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0625
def c28469 : Cut := ⟨28469,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28469 : AnnotatedLeaf := [⟨⟨28988047632020584,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1885433569265726,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨11848933221720469,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8652866988813775,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3059651623732889,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17622661002374490,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t28469 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c28481 : Cut := ⟨28481,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28481 : AnnotatedLeaf := [⟨⟨28988047632020584,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1885433569265726,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨11848933221720469,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8652866988813775,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3059651623732889,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17622661002374490,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t28481 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c28483 : Cut := ⟨28483,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28483 : AnnotatedLeaf := [⟨⟨28988047632020584,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1885433569265726,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨11848933221720469,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8652866988813775,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3059651623732889,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17622661002374490,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t28483 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c28559 : Cut := ⟨28559,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28559 : AnnotatedLeaf := [⟨⟨15198241400704510,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3405204107577353,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5075895744044799,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6336249718302997,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9252051112649110,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨32789951954649164,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t28559 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c28560 : Cut := ⟨28560,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f28560 : AnnotatedLeaf := [⟨⟨6408054095619226,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6241856209332101,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨4726062316867850,[2, 7, 1, 8, 4, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨19888798692006217,[0, 6, 2, 7, 1, 3, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨33472754694983058,[0, 6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨1320068029119481,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t28560 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)
def c28738 : Cut := ⟨28738,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,14148475504056880),(0,1359848396685639),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28738 : AnnotatedLeaf := [⟨⟨21559992402558,[0, 6, 2, 7, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨3481974045205401,[0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨39326719143732345,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨54761609686242,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨19686513478247256,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨9486065768654132,[0, 6, 2, 7, 1, 5]⟩,.terminal⟩]
def t28738 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c28912 : Cut := ⟨28912,[(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,5439393586742556),(0,8610882487532388)]⟩
def f28912 : AnnotatedLeaf := [⟨⟨2029677380146940,[0, 5, 10, 1, 6, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43755440954218582,[7, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨2689844917428433,[0, 9, 5, 1, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3038439237142410,[0, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨3423923802412074,[0, 5, 3, 11, 4, 8]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17120267746579495,[4, 0, 5, 1]⟩,.terminal⟩]
def t28912 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def c28922 : Cut := ⟨28922,[(56593902016227524,61310060517579817),(7074237752028440,28296951008113761),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-5439393586742557),(-16507507044530743,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f28922 : AnnotatedLeaf := [⟨⟨164292755558356,[0, 2, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8123046306884934,[0, 2, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30477256523682888,[0, 9, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5132186987316144,[0, 5, 6, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5244120461261127,[0, 5, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22916691003224484,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t28922 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) (.branch (1,3) .done .done))
def cuts : List Cut := [c28469,c28481,c28483,c28559,c28560,c28738,c28912,c28922]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28469,t28469,c28469.box),(f28481,t28481,c28481.box),(f28483,t28483,c28483.box),(f28559,t28559,c28559.box),(f28560,t28560,c28560.box),(f28738,t28738,c28738.box),(f28912,t28912,c28912.box),(f28922,t28922,c28922.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28469 : FifthStrict.CornerKernel.rawCheck f28469 t28469 c28469.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28469 : StrictCut c28469 := physical c28469 f28469 t28469 check28469
theorem check28481 : FifthStrict.CornerKernel.rawCheck f28481 t28481 c28481.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28481 : StrictCut c28481 := physical c28481 f28481 t28481 check28481
theorem check28483 : FifthStrict.CornerKernel.rawCheck f28483 t28483 c28483.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28483 : StrictCut c28483 := physical c28483 f28483 t28483 check28483
theorem check28559 : FifthStrict.CornerKernel.rawCheck f28559 t28559 c28559.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28559 : StrictCut c28559 := physical c28559 f28559 t28559 check28559
theorem check28560 : FifthStrict.CornerKernel.rawCheck f28560 t28560 c28560.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28560 : StrictCut c28560 := physical c28560 f28560 t28560 check28560
theorem check28738 : FifthStrict.CornerKernel.rawCheck f28738 t28738 c28738.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28738 : StrictCut c28738 := physical c28738 f28738 t28738 check28738
theorem check28912 : FifthStrict.CornerKernel.rawCheck f28912 t28912 c28912.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28912 : StrictCut c28912 := physical c28912 f28912 t28912 check28912
theorem check28922 : FifthStrict.CornerKernel.rawCheck f28922 t28922 c28922.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28922 : StrictCut c28922 := physical c28922 f28922 t28922 check28922
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28469
  · exact area28481
  · exact area28483
  · exact area28559
  · exact area28560
  · exact area28738
  · exact area28912
  · exact area28922
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0625
