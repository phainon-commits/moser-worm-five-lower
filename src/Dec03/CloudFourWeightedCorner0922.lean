import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0922
def c19206 : Cut := ⟨19206,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19206 : AnnotatedLeaf := [⟨⟨44780560389463819,[0, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15832587660425023,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11444445988039093,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19206 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done))) .done)
def c19479 : Cut := ⟨19479,[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f19479 : AnnotatedLeaf := [⟨⟨47803579301482113,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4998757580148143,[2, 7, 10, 3, 4, 12, 0, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19255257156297679,[2, 7, 10, 3, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t19479 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,0) (.branch (0,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done) .done))
def c19489 : Cut := ⟨19489,[(14148475504056880,16506554754733027),(240524083568966969,254672559073023850),(8842797190035550,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f19489 : AnnotatedLeaf := [⟨⟨3366898644102658,[0, 9, 10, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36979893668486781,[0, 9, 2, 10, 1, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨31710801725338496,[0, 7, 8, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t19489 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) .done)) .done)
def c19734 : Cut := ⟨19734,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f19734 : AnnotatedLeaf := [⟨⟨14869383280511310,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨458605873510779,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨56729604883905845,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19734 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (0,0) (.branch (1,0) .done (.branch (2,3) (.branch (0,3) .done .done) .done)) .done) .done) .done)
def c20226 : Cut := ⟨20226,[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20226 : AnnotatedLeaf := [⟨⟨41733043378357554,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19960489676966170,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10364060982604211,[0, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t20226 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done))) .done)
def c20304 : Cut := ⟨20304,[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8540709920154492,10878787173485113),(10763603109415485,11816372484644957),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]⟩
def f20304 : AnnotatedLeaf := [⟨⟨24858130688937844,[0, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7863668872249920,[0, 2, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39335794476740171,[0, 8, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t20304 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (1,1) (.branch (1,3) (.branch (0,0) .done (.branch (2,0) .done .done)) .done) .done) .done))
def c20854 : Cut := ⟨20854,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20854 : AnnotatedLeaf := [⟨⟨20366680764555677,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15834689652500703,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35856223620871554,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t20854 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (2,0) .done .done)))) .done) .done)
def c20909 : Cut := ⟨20909,[(71921417145622478,73100456770960552),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20909 : AnnotatedLeaf := [⟨⟨1897004289485961,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4940354972237996,[0, 6, 2, 10, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨65220234776203977,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20909 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) (.branch (2,0) (.branch (1,1) .done .done) .done) .done))) .done)
def cuts : List Cut := [c19206,c19479,c19489,c19734,c20226,c20304,c20854,c20909]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19206,t19206,c19206.box),(f19479,t19479,c19479.box),(f19489,t19489,c19489.box),(f19734,t19734,c19734.box),(f20226,t20226,c20226.box),(f20304,t20304,c20304.box),(f20854,t20854,c20854.box),(f20909,t20909,c20909.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19206 : FifthStrict.CornerKernel.rawCheck f19206 t19206 c19206.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19206 : StrictCut c19206 := physical c19206 f19206 t19206 check19206
theorem check19479 : FifthStrict.CornerKernel.rawCheck f19479 t19479 c19479.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19479 : StrictCut c19479 := physical c19479 f19479 t19479 check19479
theorem check19489 : FifthStrict.CornerKernel.rawCheck f19489 t19489 c19489.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19489 : StrictCut c19489 := physical c19489 f19489 t19489 check19489
theorem check19734 : FifthStrict.CornerKernel.rawCheck f19734 t19734 c19734.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19734 : StrictCut c19734 := physical c19734 f19734 t19734 check19734
theorem check20226 : FifthStrict.CornerKernel.rawCheck f20226 t20226 c20226.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20226 : StrictCut c20226 := physical c20226 f20226 t20226 check20226
theorem check20304 : FifthStrict.CornerKernel.rawCheck f20304 t20304 c20304.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20304 : StrictCut c20304 := physical c20304 f20304 t20304 check20304
theorem check20854 : FifthStrict.CornerKernel.rawCheck f20854 t20854 c20854.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20854 : StrictCut c20854 := physical c20854 f20854 t20854 check20854
theorem check20909 : FifthStrict.CornerKernel.rawCheck f20909 t20909 c20909.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20909 : StrictCut c20909 := physical c20909 f20909 t20909 check20909
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19206
  · exact area19479
  · exact area19489
  · exact area19734
  · exact area20226
  · exact area20304
  · exact area20854
  · exact area20909
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0922
