import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0293
def c30395 : Cut := ⟨30395,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-12332829437241117,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30395 : AnnotatedLeaf := [⟨⟨26294253814323684,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25441476688466780,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20321863535137471,[2, 7, 10, 3, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t30395 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c30401 : Cut := ⟨30401,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-11301783264886261,-10763603109415486),(4759469388399736,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30401 : AnnotatedLeaf := [⟨⟨13331015329102045,[6, 2, 10, 11, 5, 0]⟩,.terminal⟩,⟨⟨12110173345161364,[0, 6, 2, 10, 1, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨46616405363664525,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t30401 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c30430 : Cut := ⟨30430,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11466083946779961,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30430 : AnnotatedLeaf := [⟨⟨19556929463828531,[4, 0, 5, 6, 10, 1]⟩,(.rotate 1 .terminal)⟩,⟨⟨23431231607538437,[4, 0, 5, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29069432966560966,[2, 1, 7, 4, 8, 9]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t30430 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c30503 : Cut := ⟨30503,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4843621399236970),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f30503 : AnnotatedLeaf := [⟨⟨24395668581224530,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨26584227119559985,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨21077698337143419,[0, 2, 1, 4]⟩,.terminal⟩]
def t30503 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c30519 : Cut := ⟨30519,[(60131020892241743,61310060517579817),(77816615272312842,84890853024341283),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-5538791273110355),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30519 : AnnotatedLeaf := [⟨⟨26935435229504658,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3606525236087438,[0, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨41515633572335838,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30519 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c30542 : Cut := ⟨30542,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-19037877553598949,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]⟩
def f30542 : AnnotatedLeaf := [⟨⟨11839449217365979,[0, 5, 6, 12, 1, 10]⟩,.terminal⟩,⟨⟨35037268600273797,[0, 2, 12, 1, 7, 10]⟩,.terminal⟩,⟨⟨25180876220288159,[0, 5, 6, 12, 1, 4]⟩,.terminal⟩]
def t30542 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c30543 : Cut := ⟨30543,[(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4507035333454224),(-21757574346970227,-17678029156913310),(-10598493941316680,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2071588094452033)]⟩
def f30543 : AnnotatedLeaf := [⟨⟨35869194348086352,[4, 0, 5, 1, 9, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7142787912075078,[2, 12, 1, 7, 4, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29045611777766505,[4, 0, 5, 12, 1, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t30543 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c30546 : Cut := ⟨30546,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6996342021120067),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f30546 : AnnotatedLeaf := [⟨⟨22910280854626745,[0, 8, 2, 1, 7, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨11259013347088872,[11, 5, 1, 4]⟩,.terminal⟩,⟨⟨37888299836212317,[0, 5, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t30546 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c30395,c30401,c30430,c30503,c30519,c30542,c30543,c30546]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30395,t30395,c30395.box),(f30401,t30401,c30401.box),(f30430,t30430,c30430.box),(f30503,t30503,c30503.box),(f30519,t30519,c30519.box),(f30542,t30542,c30542.box),(f30543,t30543,c30543.box),(f30546,t30546,c30546.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30395 : FifthStrict.CornerKernel.rawCheck f30395 t30395 c30395.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30395 : StrictCut c30395 := physical c30395 f30395 t30395 check30395
theorem check30401 : FifthStrict.CornerKernel.rawCheck f30401 t30401 c30401.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30401 : StrictCut c30401 := physical c30401 f30401 t30401 check30401
theorem check30430 : FifthStrict.CornerKernel.rawCheck f30430 t30430 c30430.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30430 : StrictCut c30430 := physical c30430 f30430 t30430 check30430
theorem check30503 : FifthStrict.CornerKernel.rawCheck f30503 t30503 c30503.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30503 : StrictCut c30503 := physical c30503 f30503 t30503 check30503
theorem check30519 : FifthStrict.CornerKernel.rawCheck f30519 t30519 c30519.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30519 : StrictCut c30519 := physical c30519 f30519 t30519 check30519
theorem check30542 : FifthStrict.CornerKernel.rawCheck f30542 t30542 c30542.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30542 : StrictCut c30542 := physical c30542 f30542 t30542 check30542
theorem check30543 : FifthStrict.CornerKernel.rawCheck f30543 t30543 c30543.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30543 : StrictCut c30543 := physical c30543 f30543 t30543 check30543
theorem check30546 : FifthStrict.CornerKernel.rawCheck f30546 t30546 c30546.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30546 : StrictCut c30546 := physical c30546 f30546 t30546 check30546
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30395
  · exact area30401
  · exact area30430
  · exact area30503
  · exact area30519
  · exact area30542
  · exact area30543
  · exact area30546
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0293
