import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0226
def c5479 : Cut := ⟨5479,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]⟩
def f5479 : AnnotatedLeaf := [⟨⟨23115237380545536,[2, 3, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨9789497463214592,[4, 0, 8, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨39152859194167808,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩]
def t5479 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (2,1) (.branch (1,3) (.branch (2,3) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done) .done) .done))
def c6917 : Cut := ⟨6917,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f6917 : AnnotatedLeaf := [⟨⟨40885164713693952,[7, 1, 3, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨16467190145175552,[7, 1, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨14705239179058432,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩]
def t6917 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done))) .done)
def c7007 : Cut := ⟨7007,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f7007 : AnnotatedLeaf := [⟨⟨40904982624251648,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨21029457242114816,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨10123154171561472,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t7007 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done (.branch (0,1) .done .done)) .done))) .done) .done)
def c8084 : Cut := ⟨8084,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f8084 : AnnotatedLeaf := [⟨⟨18908370657638400,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨4957442192856832,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨48191781187432704,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t8084 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)) .done))
def c8434 : Cut := ⟨8434,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8434 : AnnotatedLeaf := [⟨⟨50605473763018240,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨7825409947510528,[6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨13626710327399168,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t8434 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done) .done))
def c9994 : Cut := ⟨9994,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]⟩
def f9994 : AnnotatedLeaf := [⟨⟨6081513459316480,[0, 9, 10, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨19523713308144896,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨46452367270466560,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩]
def t9994 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (1,3) .done (.branch (2,0) (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done)) .done))
def c10543 : Cut := ⟨10543,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f10543 : AnnotatedLeaf := [⟨⟨64549213689314816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨5934610183448576,[0, 6, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨1573770165164544,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩]
def t10543 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done) .done)))
def c10669 : Cut := ⟨10669,[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def f10669 : AnnotatedLeaf := [⟨⟨27642224863399680,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨1584453329047040,[0, 2, 3, 1, 6, 12]⟩,.terminal⟩,⟨⟨42830915845481216,[1, 6, 12, 0, 7, 2]⟩,.terminal⟩]
def t10669 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) (.branch (2,1) (.branch (0,3) (.branch (2,0) .done .done) .done) .done) .done))))
def cuts : List Cut := [c5479,c6917,c7007,c8084,c8434,c9994,c10543,c10669]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5479,t5479,c5479.box),(f6917,t6917,c6917.box),(f7007,t7007,c7007.box),(f8084,t8084,c8084.box),(f8434,t8434,c8434.box),(f9994,t9994,c9994.box),(f10543,t10543,c10543.box),(f10669,t10669,c10669.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5479 : FifthStrict.CornerKernel.rawCheck f5479 t5479 c5479.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5479 : StrictCut c5479 := physical c5479 f5479 t5479 check5479
theorem check6917 : FifthStrict.CornerKernel.rawCheck f6917 t6917 c6917.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6917 : StrictCut c6917 := physical c6917 f6917 t6917 check6917
theorem check7007 : FifthStrict.CornerKernel.rawCheck f7007 t7007 c7007.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7007 : StrictCut c7007 := physical c7007 f7007 t7007 check7007
theorem check8084 : FifthStrict.CornerKernel.rawCheck f8084 t8084 c8084.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8084 : StrictCut c8084 := physical c8084 f8084 t8084 check8084
theorem check8434 : FifthStrict.CornerKernel.rawCheck f8434 t8434 c8434.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8434 : StrictCut c8434 := physical c8434 f8434 t8434 check8434
theorem check9994 : FifthStrict.CornerKernel.rawCheck f9994 t9994 c9994.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9994 : StrictCut c9994 := physical c9994 f9994 t9994 check9994
theorem check10543 : FifthStrict.CornerKernel.rawCheck f10543 t10543 c10543.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10543 : StrictCut c10543 := physical c10543 f10543 t10543 check10543
theorem check10669 : FifthStrict.CornerKernel.rawCheck f10669 t10669 c10669.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10669 : StrictCut c10669 := physical c10669 f10669 t10669 check10669
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5479
  · exact area6917
  · exact area7007
  · exact area8084
  · exact area8434
  · exact area9994
  · exact area10543
  · exact area10669
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0226
