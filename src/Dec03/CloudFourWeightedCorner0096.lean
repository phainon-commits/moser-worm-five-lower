import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0096
def c9968 : Cut := ⟨9968,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f9968 : AnnotatedLeaf := [⟨⟨33422002153601542,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨25140637098049559,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3921883642676292,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨9573071143600541,[0, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t9968 : CornerProof.Search := (.branch (0,3) .done .done)
def c9971 : Cut := ⟨9971,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f9971 : AnnotatedLeaf := [⟨⟨12778893830624783,[0, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16399977226330199,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10664609305862269,[0, 6, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨32214113675110683,[0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9971 : CornerProof.Search := (.branch (2,3) .done .done)
def c10080 : Cut := ⟨10080,[(4716158501352293,7074237752028440),(129104838974519034,129546978834020811),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10080 : AnnotatedLeaf := [⟨⟨16456724743362889,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩,⟨⟨1034968483371123,[9, 2, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩,⟨⟨27084864692076246,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨27481036119117676,[9, 8, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩]
def t10080 : CornerProof.Search := (.branch (2,1) .done .done)
def c10158 : Cut := ⟨10158,[(56593902016227524,58951981266903670),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(-1076360310941549,0),(-10878787173485114,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f10158 : AnnotatedLeaf := [⟨⟨19543767908547792,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7793254767816809,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7867116756067040,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36853454605496293,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t10158 : CornerProof.Search := (.branch (2,1) .done .done)
def c10205 : Cut := ⟨10205,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f10205 : AnnotatedLeaf := [⟨⟨25619032508898945,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16139117566985824,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨20436618856522573,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9862825105520591,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t10205 : CornerProof.Search := (.branch (2,0) .done .done)
def c10247 : Cut := ⟨10247,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f10247 : AnnotatedLeaf := [⟨⟨5043721302655028,[0, 9, 2, 7, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨3528231709410399,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26189185699708259,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨37296455326154249,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t10247 : CornerProof.Search := (.branch (2,3) .done .done)
def c10252 : Cut := ⟨10252,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f10252 : AnnotatedLeaf := [⟨⟨1261402483048690,[0, 9, 2, 7, 8, 1, 3, 5]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8862144940042039,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28505028069189002,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33429018545648203,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10252 : CornerProof.Search := (.branch (2,3) .done .done)
def c10266 : Cut := ⟨10266,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-12679778826198396,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10266 : AnnotatedLeaf := [⟨⟨2500287256190904,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10989328062367719,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34921453383737991,[7, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23646525335631320,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t10266 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c9968,c9971,c10080,c10158,c10205,c10247,c10252,c10266]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9968,t9968,c9968.box),(f9971,t9971,c9971.box),(f10080,t10080,c10080.box),(f10158,t10158,c10158.box),(f10205,t10205,c10205.box),(f10247,t10247,c10247.box),(f10252,t10252,c10252.box),(f10266,t10266,c10266.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9968 : FifthStrict.CornerKernel.rawCheck f9968 t9968 c9968.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9968 : StrictCut c9968 := physical c9968 f9968 t9968 check9968
theorem check9971 : FifthStrict.CornerKernel.rawCheck f9971 t9971 c9971.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9971 : StrictCut c9971 := physical c9971 f9971 t9971 check9971
theorem check10080 : FifthStrict.CornerKernel.rawCheck f10080 t10080 c10080.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10080 : StrictCut c10080 := physical c10080 f10080 t10080 check10080
theorem check10158 : FifthStrict.CornerKernel.rawCheck f10158 t10158 c10158.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10158 : StrictCut c10158 := physical c10158 f10158 t10158 check10158
theorem check10205 : FifthStrict.CornerKernel.rawCheck f10205 t10205 c10205.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10205 : StrictCut c10205 := physical c10205 f10205 t10205 check10205
theorem check10247 : FifthStrict.CornerKernel.rawCheck f10247 t10247 c10247.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10247 : StrictCut c10247 := physical c10247 f10247 t10247 check10247
theorem check10252 : FifthStrict.CornerKernel.rawCheck f10252 t10252 c10252.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10252 : StrictCut c10252 := physical c10252 f10252 t10252 check10252
theorem check10266 : FifthStrict.CornerKernel.rawCheck f10266 t10266 c10266.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10266 : StrictCut c10266 := physical c10266 f10266 t10266 check10266
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9968
  · exact area9971
  · exact area10080
  · exact area10158
  · exact area10205
  · exact area10247
  · exact area10252
  · exact area10266
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0096
