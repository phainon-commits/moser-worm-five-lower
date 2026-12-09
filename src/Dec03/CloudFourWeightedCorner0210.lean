import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0210
def c29441 : Cut := ⟨29441,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f29441 : AnnotatedLeaf := [⟨⟨5002362261289890,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5237812179191077,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5252583841853664,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16521537522781055,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10459489654270745,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨29583808578541502,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t29441 : CornerProof.Search := (.branch (1,3) .done .done)
def c29455 : Cut := ⟨29455,[(9432317002704587,11790396253380733),(145021873916583025,162707468296654125),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f29455 : AnnotatedLeaf := [⟨⟨9389654518757301,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24079184494508141,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23807159510967589,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1354289477564786,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6930236816695234,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6497069219434882,[0, 8, 3, 1, 11, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t29455 : CornerProof.Search := (.branch (1,0) .done .done)
def c29669 : Cut := ⟨29669,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f29669 : AnnotatedLeaf := [⟨⟨8868805502820536,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8918133825806564,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7810221801386728,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12152305768531005,[2, 10, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23391418154742763,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10916708984640338,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29669 : CornerProof.Search := (.branch (1,3) .done .done)
def c30041 : Cut := ⟨30041,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(4421398595017775,5305678314021330),(-9518938776799475,-8839014578456656),(-8879972565267777,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1284949031282840)]⟩
def f30041 : AnnotatedLeaf := [⟨⟨19981889197149765,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8234839709101947,[0, 9, 6, 2, 1, 11, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2828714459602230,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19528497698920554,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7758130589591527,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13725522383561909,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30041 : CornerProof.Search := (.branch (1,0) .done .done)
def c30104 : Cut := ⟨30104,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f30104 : AnnotatedLeaf := [⟨⟨15898353921825853,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1531254139026718,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4282300960529531,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨34135655122711688,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4658506597733542,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11551523296100601,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30104 : CornerProof.Search := (.branch (1,0) .done .done)
def c30106 : Cut := ⟨30106,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f30106 : AnnotatedLeaf := [⟨⟨1965817420260554,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨22164182113693132,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨473120795438930,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1927758472549107,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨26978637485981765,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18548077750004444,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30106 : CornerProof.Search := (.branch (1,0) .done .done)
def c30219 : Cut := ⟨30219,[(56593902016227524,66026219018932111),(343100530973379353,346637649849393573),(0,14148475504056880),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30219 : AnnotatedLeaf := [⟨⟨3426550881602059,[0, 6, 2, 7, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3521843735163186,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21369956970344590,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4162996498998322,[0, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32907642758417874,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6668603193401901,[0, 9, 6, 2, 7, 1, 4, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30219 : CornerProof.Search := (.branch (0,3) .done .done)
def c30238 : Cut := ⟨30238,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30238 : AnnotatedLeaf := [⟨⟨1876411165858643,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5097394194207713,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2469385645218115,[0, 6, 2, 7, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5694020408317838,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨46174332024241837,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨10746050600083786,[0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t30238 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c29441,c29455,c29669,c30041,c30104,c30106,c30219,c30238]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29441,t29441,c29441.box),(f29455,t29455,c29455.box),(f29669,t29669,c29669.box),(f30041,t30041,c30041.box),(f30104,t30104,c30104.box),(f30106,t30106,c30106.box),(f30219,t30219,c30219.box),(f30238,t30238,c30238.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29441 : FifthStrict.CornerKernel.rawCheck f29441 t29441 c29441.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29441 : StrictCut c29441 := physical c29441 f29441 t29441 check29441
theorem check29455 : FifthStrict.CornerKernel.rawCheck f29455 t29455 c29455.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29455 : StrictCut c29455 := physical c29455 f29455 t29455 check29455
theorem check29669 : FifthStrict.CornerKernel.rawCheck f29669 t29669 c29669.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29669 : StrictCut c29669 := physical c29669 f29669 t29669 check29669
theorem check30041 : FifthStrict.CornerKernel.rawCheck f30041 t30041 c30041.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30041 : StrictCut c30041 := physical c30041 f30041 t30041 check30041
theorem check30104 : FifthStrict.CornerKernel.rawCheck f30104 t30104 c30104.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30104 : StrictCut c30104 := physical c30104 f30104 t30104 check30104
theorem check30106 : FifthStrict.CornerKernel.rawCheck f30106 t30106 c30106.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30106 : StrictCut c30106 := physical c30106 f30106 t30106 check30106
theorem check30219 : FifthStrict.CornerKernel.rawCheck f30219 t30219 c30219.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30219 : StrictCut c30219 := physical c30219 f30219 t30219 check30219
theorem check30238 : FifthStrict.CornerKernel.rawCheck f30238 t30238 c30238.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30238 : StrictCut c30238 := physical c30238 f30238 t30238 check30238
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29441
  · exact area29455
  · exact area29669
  · exact area30041
  · exact area30104
  · exact area30106
  · exact area30219
  · exact area30238
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0210
