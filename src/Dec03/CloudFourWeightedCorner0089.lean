import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0089
def c5070 : Cut := ⟨5070,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(192181206178855,2152720621883097)]⟩
def f5070 : AnnotatedLeaf := [⟨⟨28672107940427151,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4485883763473113,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18960357489529787,[0, 9, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19939244844497884,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t5070 : CornerProof.Search := (.branch (1,0) .done .done)
def c5089 : Cut := ⟨5089,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f5089 : AnnotatedLeaf := [⟨⟨5674685770570394,[7, 0, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1394867558725740,[9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43340832582936232,[7, 0, 2, 5, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨21647208125695568,[9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t5089 : CornerProof.Search := (.branch (2,1) .done .done)
def c5114 : Cut := ⟨5114,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f5114 : AnnotatedLeaf := [⟨⟨1833552820300806,[4, 7, 12, 9, 2, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23951786716354892,[7, 0, 2, 5, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨29048421706655186,[4, 7, 12, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17223832794617050,[9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t5114 : CornerProof.Search := (.branch (0,3) .done .done)
def c5118 : Cut := ⟨5118,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f5118 : AnnotatedLeaf := [⟨⟨1833552820300806,[4, 7, 12, 9, 2, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23951786716354892,[7, 0, 2, 5, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨29048421706655186,[4, 7, 12, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17223832794617050,[9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t5118 : CornerProof.Search := (.branch (0,3) .done .done)
def c5486 : Cut := ⟨5486,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,10878787173485113),(-8610882487532389,0),(-8159090380113836,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f5486 : AnnotatedLeaf := [⟨⟨29827664404902847,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14040717792581719,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5375356945045129,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22813854895398238,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t5486 : CornerProof.Search := (.branch (0,3) .done .done)
def c5503 : Cut := ⟨5503,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f5503 : AnnotatedLeaf := [⟨⟨10645590136261522,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11851791602360765,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6867109176171239,[0, 2, 1, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨42693103123134408,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t5503 : CornerProof.Search := (.branch (0,0) .done .done)
def c5514 : Cut := ⟨5514,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f5514 : AnnotatedLeaf := [⟨⟨11905333000709664,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16804204781246868,[0, 9, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23575162472432675,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19772893783538728,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t5514 : CornerProof.Search := (.branch (1,1) .done .done)
def c5522 : Cut := ⟨5522,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f5522 : AnnotatedLeaf := [⟨⟨9886465482628644,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19172795113371815,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30424435455373760,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12573897986553714,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t5522 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c5070,c5089,c5114,c5118,c5486,c5503,c5514,c5522]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5070,t5070,c5070.box),(f5089,t5089,c5089.box),(f5114,t5114,c5114.box),(f5118,t5118,c5118.box),(f5486,t5486,c5486.box),(f5503,t5503,c5503.box),(f5514,t5514,c5514.box),(f5522,t5522,c5522.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5070 : FifthStrict.CornerKernel.rawCheck f5070 t5070 c5070.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5070 : StrictCut c5070 := physical c5070 f5070 t5070 check5070
theorem check5089 : FifthStrict.CornerKernel.rawCheck f5089 t5089 c5089.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5089 : StrictCut c5089 := physical c5089 f5089 t5089 check5089
theorem check5114 : FifthStrict.CornerKernel.rawCheck f5114 t5114 c5114.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5114 : StrictCut c5114 := physical c5114 f5114 t5114 check5114
theorem check5118 : FifthStrict.CornerKernel.rawCheck f5118 t5118 c5118.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5118 : StrictCut c5118 := physical c5118 f5118 t5118 check5118
theorem check5486 : FifthStrict.CornerKernel.rawCheck f5486 t5486 c5486.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5486 : StrictCut c5486 := physical c5486 f5486 t5486 check5486
theorem check5503 : FifthStrict.CornerKernel.rawCheck f5503 t5503 c5503.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5503 : StrictCut c5503 := physical c5503 f5503 t5503 check5503
theorem check5514 : FifthStrict.CornerKernel.rawCheck f5514 t5514 c5514.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5514 : StrictCut c5514 := physical c5514 f5514 t5514 check5514
theorem check5522 : FifthStrict.CornerKernel.rawCheck f5522 t5522 c5522.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5522 : StrictCut c5522 := physical c5522 f5522 t5522 check5522
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5070
  · exact area5089
  · exact area5114
  · exact area5118
  · exact area5486
  · exact area5503
  · exact area5514
  · exact area5522
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0089
