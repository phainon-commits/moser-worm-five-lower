import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0394
def c27155 : Cut := ⟨27155,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f27155 : AnnotatedLeaf := [⟨⟨618387318660816,[0, 6, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨38429896886474174,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5885710608165209,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16497253808862644,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10626345415765091,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t27155 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c27168 : Cut := ⟨27168,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27168 : AnnotatedLeaf := [⟨⟨9083986997481945,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26471202765698862,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3881239917047169,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20704709711601437,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11916454646098521,[0, 9, 6, 2, 7, 1, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t27168 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c27184 : Cut := ⟨27184,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f27184 : AnnotatedLeaf := [⟨⟨5278045176534183,[0, 6, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨918162186686920,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15376914314818804,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18146500399595024,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32337971960293002,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t27184 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c27235 : Cut := ⟨27235,[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,0),(-3578280680443729,0)]⟩
def f27235 : AnnotatedLeaf := [⟨⟨16012259307990924,[9, 10, 1, 4]⟩,.terminal⟩,⟨⟨8118157559417431,[2, 6, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16526117719630888,[2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26851274292446803,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4549785158441888,[9, 6, 10, 1, 4]⟩,.terminal⟩]
def t27235 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done .done))
def c27287 : Cut := ⟨27287,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-16429952897219602,-12916323731298583),(-10878787173485114,-5439393586742557),(-16770738479582877,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f27287 : AnnotatedLeaf := [⟨⟨16653651662685082,[0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17908094102725650,[2, 7, 10, 1, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15101632472142926,[0, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3099985213477273,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19294230586897003,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t27287 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c27298 : Cut := ⟨27298,[(66026219018932111,75458536021636699),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f27298 : AnnotatedLeaf := [⟨⟨5216611682103614,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25557428814431258,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21906536561166637,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13787183278033740,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5589833702192685,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t27298 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c27390 : Cut := ⟨27390,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27390 : AnnotatedLeaf := [⟨⟨14026248671689531,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9136715925416017,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨7655829255000417,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨19380139936971890,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21858660248850079,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t27390 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done .done) .done)
def c27414 : Cut := ⟨27414,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f27414 : AnnotatedLeaf := [⟨⟨17887044782470478,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4161562764886752,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16070766255297237,[0, 9, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4570279202877403,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29367941032396063,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27414 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c27155,c27168,c27184,c27235,c27287,c27298,c27390,c27414]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27155,t27155,c27155.box),(f27168,t27168,c27168.box),(f27184,t27184,c27184.box),(f27235,t27235,c27235.box),(f27287,t27287,c27287.box),(f27298,t27298,c27298.box),(f27390,t27390,c27390.box),(f27414,t27414,c27414.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27155 : FifthStrict.CornerKernel.rawCheck f27155 t27155 c27155.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27155 : StrictCut c27155 := physical c27155 f27155 t27155 check27155
theorem check27168 : FifthStrict.CornerKernel.rawCheck f27168 t27168 c27168.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27168 : StrictCut c27168 := physical c27168 f27168 t27168 check27168
theorem check27184 : FifthStrict.CornerKernel.rawCheck f27184 t27184 c27184.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27184 : StrictCut c27184 := physical c27184 f27184 t27184 check27184
theorem check27235 : FifthStrict.CornerKernel.rawCheck f27235 t27235 c27235.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27235 : StrictCut c27235 := physical c27235 f27235 t27235 check27235
theorem check27287 : FifthStrict.CornerKernel.rawCheck f27287 t27287 c27287.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27287 : StrictCut c27287 := physical c27287 f27287 t27287 check27287
theorem check27298 : FifthStrict.CornerKernel.rawCheck f27298 t27298 c27298.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27298 : StrictCut c27298 := physical c27298 f27298 t27298 check27298
theorem check27390 : FifthStrict.CornerKernel.rawCheck f27390 t27390 c27390.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27390 : StrictCut c27390 := physical c27390 f27390 t27390 check27390
theorem check27414 : FifthStrict.CornerKernel.rawCheck f27414 t27414 c27414.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27414 : StrictCut c27414 := physical c27414 f27414 t27414 check27414
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27155
  · exact area27168
  · exact area27184
  · exact area27235
  · exact area27287
  · exact area27298
  · exact area27390
  · exact area27414
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0394
