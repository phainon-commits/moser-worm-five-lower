import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0311
def c6569 : Cut := ⟨6569,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6569 : AnnotatedLeaf := [⟨⟨25289469536519108,[9, 2, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1968045583217578,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨35552624296660275,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9247454621530973,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t6569 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done .done) .done)
def c6570 : Cut := ⟨6570,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6570 : AnnotatedLeaf := [⟨⟨25289469536519108,[9, 2, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1968045583217578,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨35552624296660275,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9247454621530973,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t6570 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done .done) .done)
def c6571 : Cut := ⟨6571,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6571 : AnnotatedLeaf := [⟨⟨25289469536519108,[9, 2, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1968045583217578,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨35552624296660275,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9247454621530973,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t6571 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done .done) .done)
def c6573 : Cut := ⟨6573,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,13363691142155237),(-10878787173485114,-5439393586742557),(2857934603789430,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6573 : AnnotatedLeaf := [⟨⟨9800369546176187,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20874862046591769,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29734093481934073,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11648268963225904,[9, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t6573 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done .done))
def c6589 : Cut := ⟨6589,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,15031980809112332),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6589 : AnnotatedLeaf := [⟨⟨31196241936788968,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4663035773148290,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13507748467983080,[4, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22690567860007597,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t6589 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done .done) .done)
def c6593 : Cut := ⟨6593,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6593 : AnnotatedLeaf := [⟨⟨4361672972540760,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38359351891822593,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1332736330612101,[0, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28003832842952481,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6593 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c6624 : Cut := ⟨6624,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6624 : AnnotatedLeaf := [⟨⟨21160478029116597,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4267919197225982,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨7905807288552171,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨38723389523033184,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6624 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c6648 : Cut := ⟨6648,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4654713769555255),(0,2719696793371278),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6648 : AnnotatedLeaf := [⟨⟨14282462359626965,[7, 10, 1, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨1240246229323966,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨30622775609863385,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25912109839113618,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6648 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def cuts : List Cut := [c6569,c6570,c6571,c6573,c6589,c6593,c6624,c6648]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6569,t6569,c6569.box),(f6570,t6570,c6570.box),(f6571,t6571,c6571.box),(f6573,t6573,c6573.box),(f6589,t6589,c6589.box),(f6593,t6593,c6593.box),(f6624,t6624,c6624.box),(f6648,t6648,c6648.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6569 : FifthStrict.CornerKernel.rawCheck f6569 t6569 c6569.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6569 : StrictCut c6569 := physical c6569 f6569 t6569 check6569
theorem check6570 : FifthStrict.CornerKernel.rawCheck f6570 t6570 c6570.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6570 : StrictCut c6570 := physical c6570 f6570 t6570 check6570
theorem check6571 : FifthStrict.CornerKernel.rawCheck f6571 t6571 c6571.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6571 : StrictCut c6571 := physical c6571 f6571 t6571 check6571
theorem check6573 : FifthStrict.CornerKernel.rawCheck f6573 t6573 c6573.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6573 : StrictCut c6573 := physical c6573 f6573 t6573 check6573
theorem check6589 : FifthStrict.CornerKernel.rawCheck f6589 t6589 c6589.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6589 : StrictCut c6589 := physical c6589 f6589 t6589 check6589
theorem check6593 : FifthStrict.CornerKernel.rawCheck f6593 t6593 c6593.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6593 : StrictCut c6593 := physical c6593 f6593 t6593 check6593
theorem check6624 : FifthStrict.CornerKernel.rawCheck f6624 t6624 c6624.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6624 : StrictCut c6624 := physical c6624 f6624 t6624 check6624
theorem check6648 : FifthStrict.CornerKernel.rawCheck f6648 t6648 c6648.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6648 : StrictCut c6648 := physical c6648 f6648 t6648 check6648
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6569
  · exact area6570
  · exact area6571
  · exact area6573
  · exact area6589
  · exact area6593
  · exact area6624
  · exact area6648
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0311
