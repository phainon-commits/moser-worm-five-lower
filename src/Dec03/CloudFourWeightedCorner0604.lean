import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0604
def c5862 : Cut := ⟨5862,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8573468743556016,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5862 : AnnotatedLeaf := [⟨⟨2264282638930814,[2, 7, 10, 1, 11, 3, 4, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨2495635362035004,[0, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3771159187960089,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨9643217049668643,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19684625733085163,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨34198674066248220,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5862 : CornerProof.Search := (.branch (1,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)
def c6284 : Cut := ⟨6284,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16763566587248282,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6284 : AnnotatedLeaf := [⟨⟨12986084633641739,[8, 5, 1, 11, 4, 0, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2125975941452761,[9, 8, 5, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19095338801100583,[9, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16886479765027199,[8, 10, 1, 4, 9]⟩,.terminal⟩,⟨⟨19438827768219378,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1524887128486273,[2, 5, 10, 1, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t6284 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (1,1) .done .done) .done))
def c6343 : Cut := ⟨6343,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f6343 : AnnotatedLeaf := [⟨⟨6501425533340039,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2839754977216819,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18433978134177010,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9443270773041072,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23437881779460966,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11401282840692027,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t6343 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) .done .done)))
def c6574 : Cut := ⟨6574,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,15030631170376001),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6574 : AnnotatedLeaf := [⟨⟨4523068436358039,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1877969123099338,[4, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18871407361663953,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5425500162036103,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20736585685360807,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20623063269409693,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t6574 : CornerProof.Search := (.branch (0,0) (.branch (0,1) .done .done) (.branch (0,1) .done .done))
def c6588 : Cut := ⟨6588,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,15029106431686159),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6588 : AnnotatedLeaf := [⟨⟨14381378989496966,[9, 8, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12346502942170566,[0, 2, 1, 11, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19305341507609681,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4812244064028340,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3049669773461191,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18162456761161189,[4, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t6588 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def c6594 : Cut := ⟨6594,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6594 : AnnotatedLeaf := [⟨⟨870163614491939,[2, 7, 10, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4649236311544462,[0, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21558716932646162,[0, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6769613738228447,[2, 7, 10, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32974460291309722,[0, 9, 2, 7, 10, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5235403149707201,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t6594 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)
def c6663 : Cut := ⟨6663,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6663 : AnnotatedLeaf := [⟨⟨26837961030267910,[0, 9, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6216172150844582,[0, 7, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10368482148348423,[0, 9, 6, 2, 10, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3047604894094045,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4976694126291176,[7, 8, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20610679688081797,[0, 9, 6, 2, 10, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t6663 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done)
def c6766 : Cut := ⟨6766,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6766 : AnnotatedLeaf := [⟨⟨24387914727372570,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13110123409987000,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11887359002717745,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15175737351366922,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨623279596945535,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6873179949538160,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6766 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c5862,c6284,c6343,c6574,c6588,c6594,c6663,c6766]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5862,t5862,c5862.box),(f6284,t6284,c6284.box),(f6343,t6343,c6343.box),(f6574,t6574,c6574.box),(f6588,t6588,c6588.box),(f6594,t6594,c6594.box),(f6663,t6663,c6663.box),(f6766,t6766,c6766.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5862 : FifthStrict.CornerKernel.rawCheck f5862 t5862 c5862.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5862 : StrictCut c5862 := physical c5862 f5862 t5862 check5862
theorem check6284 : FifthStrict.CornerKernel.rawCheck f6284 t6284 c6284.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6284 : StrictCut c6284 := physical c6284 f6284 t6284 check6284
theorem check6343 : FifthStrict.CornerKernel.rawCheck f6343 t6343 c6343.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6343 : StrictCut c6343 := physical c6343 f6343 t6343 check6343
theorem check6574 : FifthStrict.CornerKernel.rawCheck f6574 t6574 c6574.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6574 : StrictCut c6574 := physical c6574 f6574 t6574 check6574
theorem check6588 : FifthStrict.CornerKernel.rawCheck f6588 t6588 c6588.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6588 : StrictCut c6588 := physical c6588 f6588 t6588 check6588
theorem check6594 : FifthStrict.CornerKernel.rawCheck f6594 t6594 c6594.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6594 : StrictCut c6594 := physical c6594 f6594 t6594 check6594
theorem check6663 : FifthStrict.CornerKernel.rawCheck f6663 t6663 c6663.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6663 : StrictCut c6663 := physical c6663 f6663 t6663 check6663
theorem check6766 : FifthStrict.CornerKernel.rawCheck f6766 t6766 c6766.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6766 : StrictCut c6766 := physical c6766 f6766 t6766 check6766
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5862
  · exact area6284
  · exact area6343
  · exact area6574
  · exact area6588
  · exact area6594
  · exact area6663
  · exact area6766
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0604
