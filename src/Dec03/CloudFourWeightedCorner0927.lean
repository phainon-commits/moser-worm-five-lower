import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0927
def c30137 : Cut := ⟨30137,[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f30137 : AnnotatedLeaf := [⟨⟨19681072429007965,[2, 1, 4, 12, 0, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨29903581878252941,[8, 0, 2, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22472939730667029,[2, 6, 1, 11, 4, 0, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t30137 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (1,1) .done .done) .done) (.branch (1,1) (.branch (2,1) (.branch (2,0) .done .done) .done) .done))
def c30258 : Cut := ⟨30258,[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f30258 : AnnotatedLeaf := [⟨⟨11885269848781163,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨25959970060728046,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34212354128418726,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t30258 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done)) .done)
def c30320 : Cut := ⟨30320,[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f30320 : AnnotatedLeaf := [⟨⟨25548490743957690,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34194196369491305,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12314906924478940,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t30320 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done))) .done) .done)
def c30605 : Cut := ⟨30605,[(70742377520284405,75458536021636699),(0,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-636359347923391),(0,2719696793371278),(0,6949454144679586)]⟩
def f30605 : AnnotatedLeaf := [⟨⟨20765271453259336,[4, 5, 6, 12, 1, 3, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23719299470384361,[4, 0, 2, 1, 9, 7, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27573023114284237,[4, 0, 2, 12, 1, 3, 8]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩]
def t30605 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (0,3) (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) .done)))
def c30681 : Cut := ⟨30681,[(0,1179039625338073),(122030601222490594,123799160660497704),(5305678314021330,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f30681 : AnnotatedLeaf := [⟨⟨10771770405354120,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨6969656355859247,[4, 7, 0, 2, 3, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨54316167276714568,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t30681 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done)) .done)
def c30688 : Cut := ⟨30688,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-10878787173485114,-8159090380113836),(10763603109415485,12907357604872444),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(6458161865649291,8610882487532388)]⟩
def f30688 : AnnotatedLeaf := [⟨⟨9950248631149386,[4, 12, 0, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨41608015526241377,[4, 12, 0, 1, 11, 6]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20499329880537172,[0, 8, 1, 11, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t30688 : CornerProof.Search := (.branch (2,1) (.branch (0,1) (.branch (1,3) (.branch (1,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done) .done) .done)
def c30783 : Cut := ⟨30783,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,2152720621883097)]⟩
def f30783 : AnnotatedLeaf := [⟨⟨28354684510914884,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22907838007220984,[0, 9, 8, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20795071519792067,[0, 9, 2, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30783 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,1) (.branch (2,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done) .done)) .done)
def c30789 : Cut := ⟨30789,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30789 : AnnotatedLeaf := [⟨⟨13262382344278364,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25895931540157817,[0, 9, 8, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨32899280153491754,[0, 9, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30789 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))) .done)
def cuts : List Cut := [c30137,c30258,c30320,c30605,c30681,c30688,c30783,c30789]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30137,t30137,c30137.box),(f30258,t30258,c30258.box),(f30320,t30320,c30320.box),(f30605,t30605,c30605.box),(f30681,t30681,c30681.box),(f30688,t30688,c30688.box),(f30783,t30783,c30783.box),(f30789,t30789,c30789.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30137 : FifthStrict.CornerKernel.rawCheck f30137 t30137 c30137.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30137 : StrictCut c30137 := physical c30137 f30137 t30137 check30137
theorem check30258 : FifthStrict.CornerKernel.rawCheck f30258 t30258 c30258.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30258 : StrictCut c30258 := physical c30258 f30258 t30258 check30258
theorem check30320 : FifthStrict.CornerKernel.rawCheck f30320 t30320 c30320.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30320 : StrictCut c30320 := physical c30320 f30320 t30320 check30320
theorem check30605 : FifthStrict.CornerKernel.rawCheck f30605 t30605 c30605.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30605 : StrictCut c30605 := physical c30605 f30605 t30605 check30605
theorem check30681 : FifthStrict.CornerKernel.rawCheck f30681 t30681 c30681.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30681 : StrictCut c30681 := physical c30681 f30681 t30681 check30681
theorem check30688 : FifthStrict.CornerKernel.rawCheck f30688 t30688 c30688.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30688 : StrictCut c30688 := physical c30688 f30688 t30688 check30688
theorem check30783 : FifthStrict.CornerKernel.rawCheck f30783 t30783 c30783.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30783 : StrictCut c30783 := physical c30783 f30783 t30783 check30783
theorem check30789 : FifthStrict.CornerKernel.rawCheck f30789 t30789 c30789.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30789 : StrictCut c30789 := physical c30789 f30789 t30789 check30789
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30137
  · exact area30258
  · exact area30320
  · exact area30605
  · exact area30681
  · exact area30688
  · exact area30783
  · exact area30789
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0927
