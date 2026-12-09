import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1043
def c26166 : Cut := ⟨26166,[(16506554754733027,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,12351342474301342),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f26166 : AnnotatedLeaf := [⟨⟨16712928528670763,[2, 10, 1, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12763440130071187,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11324522036166722,[8, 0, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5363982643086902,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25892720699932360,[9, 5, 6, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t26166 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) (.branch (2,1) (.branch (1,3) .done .done) (.branch (1,0) .done (.branch (0,3) (.branch (2,0) (.branch (2,2) (.branch (1,3) .done (.branch (1,2) .done .done)) .done) .done) .done))))
def c29147 : Cut := ⟨29147,[(61310060517579817,66026219018932111),(141484755040568805,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-5480747439960923),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29147 : AnnotatedLeaf := [⟨⟨9436279384979542,[8, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32135596117767254,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21550812791040954,[4, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8365084234436227,[4, 0, 9, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨569821509703956,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t29147 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,2) (.branch (1,3) .done .done) .done))) (.branch (1,3) (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)) .done)
def c30427 : Cut := ⟨30427,[(0,4716158501352293),(367860363105478894,389083076361564214),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,12375152465099294),(10878787173485113,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]⟩
def f30427 : AnnotatedLeaf := [⟨⟨12660815573290622,[0, 9, 3, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11703954783668039,[0, 9, 2, 3, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35762877043020685,[0, 9, 6, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7031958576643538,[4, 0, 9, 2, 3, 11]⟩,.terminal⟩,⟨⟨4897988061305050,[0, 9, 6, 1, 7, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t30427 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (2,0) (.branch (1,3) (.branch (1,2) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) (.branch (1,2) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)) .done) .done))
def c3529 : Cut := ⟨3529,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3529 : AnnotatedLeaf := [⟨⟨239162397203614,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20206066549172957,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14981080117317473,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8558959730823696,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8079940085037159,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19992385158373034,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t3529 : CornerProof.Search := (.branch (0,0) (.branch (0,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) (.branch (0,1) (.branch (2,0) (.branch (2,1) .done (.branch (0,3) (.branch (1,0) (.branch (2,3) .done .done) .done) .done)) .done) .done))
def c9614 : Cut := ⟨9614,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f9614 : AnnotatedLeaf := [⟨⟨11904734910773816,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2182589431360540,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7430344765895317,[0, 9, 7, 8, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26333093217798097,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7898944307123217,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16307887404976945,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t9614 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (2,2) (.branch (2,3) (.branch (1,1) (.branch (0,0) .done .done) .done) (.branch (1,0) (.branch (1,1) (.branch (2,1) .done .done) .done) .done)) .done))))
def c10841 : Cut := ⟨10841,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10841 : AnnotatedLeaf := [⟨⟨389505451464079,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14350257473097431,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18836162642161878,[2, 7, 10, 1, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨13381299653618802,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2746111740997407,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨22354257076588335,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩]
def t10841 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) (.branch (0,0) .done (.branch (2,1) (.branch (2,0) .done .done) .done))))))
def c10963 : Cut := ⟨10963,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f10963 : AnnotatedLeaf := [⟨⟨6207411394760102,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2264557759353966,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5693059459629868,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4087878839127146,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30416377429156006,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23388309155900845,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t10963 : CornerProof.Search := (.branch (2,3) (.branch (0,3) (.branch (1,0) .done (.branch (2,2) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)) .done) (.branch (0,3) (.branch (2,2) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done))
def c12741 : Cut := ⟨12741,[(67205258644270184,68384298269608258),(336026293221350912,339563412097365133),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,9518938776799473),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f12741 : AnnotatedLeaf := [⟨⟨2938718228350163,[0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4355903609216519,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44192771534859287,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨138252077821771,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2232520444112430,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18199428143567763,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t12741 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done (.branch (0,1) (.branch (1,1) (.branch (1,0) .done .done) (.branch (0,0) (.branch (1,0) .done .done) .done)) (.branch (1,0) .done (.branch (1,1) .done .done)))) .done))
def cuts : List Cut := [c26166,c29147,c30427,c3529,c9614,c10841,c10963,c12741]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26166,t26166,c26166.box),(f29147,t29147,c29147.box),(f30427,t30427,c30427.box),(f3529,t3529,c3529.box),(f9614,t9614,c9614.box),(f10841,t10841,c10841.box),(f10963,t10963,c10963.box),(f12741,t12741,c12741.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26166 : FifthStrict.CornerKernel.rawCheck f26166 t26166 c26166.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26166 : StrictCut c26166 := physical c26166 f26166 t26166 check26166
theorem check29147 : FifthStrict.CornerKernel.rawCheck f29147 t29147 c29147.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29147 : StrictCut c29147 := physical c29147 f29147 t29147 check29147
theorem check30427 : FifthStrict.CornerKernel.rawCheck f30427 t30427 c30427.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30427 : StrictCut c30427 := physical c30427 f30427 t30427 check30427
theorem check3529 : FifthStrict.CornerKernel.rawCheck f3529 t3529 c3529.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3529 : StrictCut c3529 := physical c3529 f3529 t3529 check3529
theorem check9614 : FifthStrict.CornerKernel.rawCheck f9614 t9614 c9614.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9614 : StrictCut c9614 := physical c9614 f9614 t9614 check9614
theorem check10841 : FifthStrict.CornerKernel.rawCheck f10841 t10841 c10841.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10841 : StrictCut c10841 := physical c10841 f10841 t10841 check10841
theorem check10963 : FifthStrict.CornerKernel.rawCheck f10963 t10963 c10963.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10963 : StrictCut c10963 := physical c10963 f10963 t10963 check10963
theorem check12741 : FifthStrict.CornerKernel.rawCheck f12741 t12741 c12741.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12741 : StrictCut c12741 := physical c12741 f12741 t12741 check12741
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26166
  · exact area29147
  · exact area30427
  · exact area3529
  · exact area9614
  · exact area10841
  · exact area10963
  · exact area12741
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1043
