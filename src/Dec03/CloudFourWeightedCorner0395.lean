import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0395
def c27415 : Cut := ⟨27415,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27415 : AnnotatedLeaf := [⟨⟨2204330216288100,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨39713756301249869,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨434738380752785,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11071654440016804,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18633114699620376,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27415 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done .done))
def c27429 : Cut := ⟨27429,[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27429 : AnnotatedLeaf := [⟨⟨9060209720831686,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9873593752661589,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨32955569456283956,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5098230422586523,[0, 9, 2, 7, 10, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨15069990685564179,[0, 9, 2, 7, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27429 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done .done) .done)
def c27437 : Cut := ⟨27437,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f27437 : AnnotatedLeaf := [⟨⟨16658772452264160,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22650194661236687,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨4725899759661600,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12854621835184843,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15168105329580644,[0, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t27437 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c27519 : Cut := ⟨27519,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f27519 : AnnotatedLeaf := [⟨⟨6909748969212806,[0, 9, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7803455673174382,[0, 9, 5, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7120696278722148,[5, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33859863438422337,[0, 9, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16363829678396261,[0, 5, 6, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t27519 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c27522 : Cut := ⟨27522,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27522 : AnnotatedLeaf := [⟨⟨8345200013419054,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9752089300846113,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25842458104025428,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18667946115599212,[0, 8, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9449900504038126,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27522 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c27561 : Cut := ⟨27561,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]⟩
def f27561 : AnnotatedLeaf := [⟨⟨16159393709256969,[5, 10, 1, 4, 0, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨4115965944358650,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨30769821956749515,[0, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19394301651481086,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨1618110776081714,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t27561 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c27635 : Cut := ⟨27635,[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27635 : AnnotatedLeaf := [⟨⟨9622477999790921,[0, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9188767881338767,[2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9564442525380433,[2, 5, 10, 1, 6, 0, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27250321799046340,[0, 9, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16431583832371472,[8, 5, 10, 1, 11, 6, 0, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t27635 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c27718 : Cut := ⟨27718,[(0,4716158501352293),(116724922908469264,120262041784483484),(0,14148475504056880),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f27718 : AnnotatedLeaf := [⟨⟨7268912343801208,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6755466389316071,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10568768104674574,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18665804294339833,[7, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28798642905796246,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27718 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done .done))
def cuts : List Cut := [c27415,c27429,c27437,c27519,c27522,c27561,c27635,c27718]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27415,t27415,c27415.box),(f27429,t27429,c27429.box),(f27437,t27437,c27437.box),(f27519,t27519,c27519.box),(f27522,t27522,c27522.box),(f27561,t27561,c27561.box),(f27635,t27635,c27635.box),(f27718,t27718,c27718.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27415 : FifthStrict.CornerKernel.rawCheck f27415 t27415 c27415.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27415 : StrictCut c27415 := physical c27415 f27415 t27415 check27415
theorem check27429 : FifthStrict.CornerKernel.rawCheck f27429 t27429 c27429.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27429 : StrictCut c27429 := physical c27429 f27429 t27429 check27429
theorem check27437 : FifthStrict.CornerKernel.rawCheck f27437 t27437 c27437.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27437 : StrictCut c27437 := physical c27437 f27437 t27437 check27437
theorem check27519 : FifthStrict.CornerKernel.rawCheck f27519 t27519 c27519.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27519 : StrictCut c27519 := physical c27519 f27519 t27519 check27519
theorem check27522 : FifthStrict.CornerKernel.rawCheck f27522 t27522 c27522.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27522 : StrictCut c27522 := physical c27522 f27522 t27522 check27522
theorem check27561 : FifthStrict.CornerKernel.rawCheck f27561 t27561 c27561.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27561 : StrictCut c27561 := physical c27561 f27561 t27561 check27561
theorem check27635 : FifthStrict.CornerKernel.rawCheck f27635 t27635 c27635.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27635 : StrictCut c27635 := physical c27635 f27635 t27635 check27635
theorem check27718 : FifthStrict.CornerKernel.rawCheck f27718 t27718 c27718.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27718 : StrictCut c27718 := physical c27718 f27718 t27718 check27718
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27415
  · exact area27429
  · exact area27437
  · exact area27519
  · exact area27522
  · exact area27561
  · exact area27635
  · exact area27718
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0395
