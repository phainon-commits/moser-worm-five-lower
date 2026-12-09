import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0145
def c6154 : Cut := ⟨6154,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6154 : AnnotatedLeaf := [⟨⟨17293520376846829,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24848695204192837,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16030743033641118,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9621337779666681,[9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4263297643580469,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6154 : CornerProof.Search := (.branch (2,3) .done .done)
def c6247 : Cut := ⟨6247,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6247 : AnnotatedLeaf := [⟨⟨6700419785035181,[4, 6, 0, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1661257134009368,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨20895919653470255,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20677516688820997,[5, 0, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22122480776592133,[5, 9, 7, 1, 11]⟩,.terminal⟩]
def t6247 : CornerProof.Search := (.branch (0,0) .done .done)
def c6250 : Cut := ⟨6250,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16927610744107207),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6250 : AnnotatedLeaf := [⟨⟨4106274698257433,[2, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14363665272963739,[5, 0, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16320789949386993,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10656270069847990,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26610594047471779,[5, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t6250 : CornerProof.Search := (.branch (1,0) .done .done)
def c6318 : Cut := ⟨6318,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f6318 : AnnotatedLeaf := [⟨⟨7003940069069740,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13189450272468642,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2312359972388438,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19248373009184450,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨30303470714816663,[2, 7, 10, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6318 : CornerProof.Search := (.branch (2,0) .done .done)
def c6515 : Cut := ⟨6515,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6515 : AnnotatedLeaf := [⟨⟨17035398456436811,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3279775684015743,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5261965380309432,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10651051813659221,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨35829402703506727,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6515 : CornerProof.Search := (.branch (1,3) .done .done)
def c6529 : Cut := ⟨6529,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f6529 : AnnotatedLeaf := [⟨⟨3605356101625342,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3741960438307644,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 4 7 true (.side 10 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27942289000403150,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17457771808652510,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨19310216688939288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t6529 : CornerProof.Search := (.branch (1,0) .done .done)
def c6583 : Cut := ⟨6583,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,14962091428079005),(-5439393586742557,0),(8610882487532388,16389955167921029),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6583 : AnnotatedLeaf := [⟨⟨66817205511519,[4, 0, 9, 8, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23417046830548057,[9, 2, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3979460614673952,[4, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25063364407700730,[4, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19530904979493676,[4, 0, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t6583 : CornerProof.Search := (.branch (1,0) .done .done)
def c6592 : Cut := ⟨6592,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6592 : AnnotatedLeaf := [⟨⟨12436626947864244,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨406864413301823,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13307432090245098,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18634131918041278,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨27272538668475491,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6592 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c6154,c6247,c6250,c6318,c6515,c6529,c6583,c6592]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6154,t6154,c6154.box),(f6247,t6247,c6247.box),(f6250,t6250,c6250.box),(f6318,t6318,c6318.box),(f6515,t6515,c6515.box),(f6529,t6529,c6529.box),(f6583,t6583,c6583.box),(f6592,t6592,c6592.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6154 : FifthStrict.CornerKernel.rawCheck f6154 t6154 c6154.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6154 : StrictCut c6154 := physical c6154 f6154 t6154 check6154
theorem check6247 : FifthStrict.CornerKernel.rawCheck f6247 t6247 c6247.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6247 : StrictCut c6247 := physical c6247 f6247 t6247 check6247
theorem check6250 : FifthStrict.CornerKernel.rawCheck f6250 t6250 c6250.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6250 : StrictCut c6250 := physical c6250 f6250 t6250 check6250
theorem check6318 : FifthStrict.CornerKernel.rawCheck f6318 t6318 c6318.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6318 : StrictCut c6318 := physical c6318 f6318 t6318 check6318
theorem check6515 : FifthStrict.CornerKernel.rawCheck f6515 t6515 c6515.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6515 : StrictCut c6515 := physical c6515 f6515 t6515 check6515
theorem check6529 : FifthStrict.CornerKernel.rawCheck f6529 t6529 c6529.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6529 : StrictCut c6529 := physical c6529 f6529 t6529 check6529
theorem check6583 : FifthStrict.CornerKernel.rawCheck f6583 t6583 c6583.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6583 : StrictCut c6583 := physical c6583 f6583 t6583 check6583
theorem check6592 : FifthStrict.CornerKernel.rawCheck f6592 t6592 c6592.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6592 : StrictCut c6592 := physical c6592 f6592 t6592 check6592
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6154
  · exact area6247
  · exact area6250
  · exact area6318
  · exact area6515
  · exact area6529
  · exact area6583
  · exact area6592
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0145
