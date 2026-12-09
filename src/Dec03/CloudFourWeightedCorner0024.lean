import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0024
def c29175 : Cut := ⟨29175,[(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f29175 : AnnotatedLeaf := [⟨⟨53965604847934633,[7, 0, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨18091989189993302,[7, 0, 2, 10, 1, 4]⟩,.terminal⟩]
def t29175 : CornerProof.Search := (.branch (1,0) .done .done)
def c29571 : Cut := ⟨29571,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,1076360310941548)]⟩
def f29571 : AnnotatedLeaf := [⟨⟨10636604049881834,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨61420989988046101,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29571 : CornerProof.Search := (.branch (2,3) .done .done)
def c29675 : Cut := ⟨29675,[(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f29675 : AnnotatedLeaf := [⟨⟨20005084876976655,[0, 9, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨52052509160951280,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t29675 : CornerProof.Search := (.branch (1,1) .done .done)
def c29907 : Cut := ⟨29907,[(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15050687681100518,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]⟩
def f29907 : AnnotatedLeaf := [⟨⟨48408862226709579,[4, 9, 6, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨23648731811218356,[4, 5, 2, 1, 8]⟩,.terminal⟩]
def t29907 : CornerProof.Search := (.branch (1,0) .done .done)
def c30127 : Cut := ⟨30127,[(9432317002704587,11790396253380733),(431528502873734856,452751216129820178),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-15727125462827805,-10878787173485114),(10763603109415485,15045737324390112),(-5439393586742557,-4079545190056918),(467671799704661,2152720621883097)]⟩
def f30127 : AnnotatedLeaf := [⟨⟨29883737000682113,[8, 0, 9, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨42173857037245822,[0, 9, 6, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30127 : CornerProof.Search := (.branch (2,3) .done .done)
def c30161 : Cut := ⟨30161,[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f30161 : AnnotatedLeaf := [⟨⟨59578320078826093,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12479273959101842,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t30161 : CornerProof.Search := (.branch (1,1) .done .done)
def c30165 : Cut := ⟨30165,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30165 : AnnotatedLeaf := [⟨⟨20079717160907152,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨51977876877020783,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30165 : CornerProof.Search := (.branch (0,1) .done .done)
def c30227 : Cut := ⟨30227,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f30227 : AnnotatedLeaf := [⟨⟨12129011001682729,[0, 6, 2, 7, 10, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨59928583036245206,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t30227 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c29175,c29571,c29675,c29907,c30127,c30161,c30165,c30227]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29175,t29175,c29175.box),(f29571,t29571,c29571.box),(f29675,t29675,c29675.box),(f29907,t29907,c29907.box),(f30127,t30127,c30127.box),(f30161,t30161,c30161.box),(f30165,t30165,c30165.box),(f30227,t30227,c30227.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29175 : FifthStrict.CornerKernel.rawCheck f29175 t29175 c29175.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29175 : StrictCut c29175 := physical c29175 f29175 t29175 check29175
theorem check29571 : FifthStrict.CornerKernel.rawCheck f29571 t29571 c29571.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29571 : StrictCut c29571 := physical c29571 f29571 t29571 check29571
theorem check29675 : FifthStrict.CornerKernel.rawCheck f29675 t29675 c29675.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29675 : StrictCut c29675 := physical c29675 f29675 t29675 check29675
theorem check29907 : FifthStrict.CornerKernel.rawCheck f29907 t29907 c29907.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29907 : StrictCut c29907 := physical c29907 f29907 t29907 check29907
theorem check30127 : FifthStrict.CornerKernel.rawCheck f30127 t30127 c30127.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30127 : StrictCut c30127 := physical c30127 f30127 t30127 check30127
theorem check30161 : FifthStrict.CornerKernel.rawCheck f30161 t30161 c30161.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30161 : StrictCut c30161 := physical c30161 f30161 t30161 check30161
theorem check30165 : FifthStrict.CornerKernel.rawCheck f30165 t30165 c30165.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30165 : StrictCut c30165 := physical c30165 f30165 t30165 check30165
theorem check30227 : FifthStrict.CornerKernel.rawCheck f30227 t30227 c30227.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30227 : StrictCut c30227 := physical c30227 f30227 t30227 check30227
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29175
  · exact area29571
  · exact area29675
  · exact area29907
  · exact area30127
  · exact area30161
  · exact area30165
  · exact area30227
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0024
