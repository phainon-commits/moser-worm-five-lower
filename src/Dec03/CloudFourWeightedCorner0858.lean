import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0858
def c4208 : Cut := ⟨4208,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4208 : AnnotatedLeaf := [⟨⟨1212957368730499,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15658198755592625,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5373388104654486,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18821160141368265,[9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30991889667582058,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4208 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (1,0) .done .done)))))
def c4229 : Cut := ⟨4229,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4229 : AnnotatedLeaf := [⟨⟨6509412030265821,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8874080623101995,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12302226708866170,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25455622289296743,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18916252386397205,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4229 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done .done)))))
def c4519 : Cut := ⟨4519,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4519 : AnnotatedLeaf := [⟨⟨4690823631367512,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10350696378216341,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2116349623350047,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨36362163119099533,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18537561285894501,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4519 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,1) (.branch (1,1) (.branch (0,0) .done .done) .done) .done) .done))
def c4840 : Cut := ⟨4840,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f4840 : AnnotatedLeaf := [⟨⟨4485222779163003,[0, 8, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12054920590859397,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7864298295333841,[0, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12139902579079156,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35513249793492536,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t4840 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (2,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done) .done))
def c4917 : Cut := ⟨4917,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4917 : AnnotatedLeaf := [⟨⟨26936755495678056,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨244289871480165,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27810955128069654,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6358192186100019,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10707401356600039,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4917 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (2,0) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done) .done)
def c4940 : Cut := ⟨4940,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4940 : AnnotatedLeaf := [⟨⟨26936755495678056,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨244289871480165,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨27810955128069654,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨6358192186100019,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10707401356600039,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4940 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (0,0) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done) .done)
def c5033 : Cut := ⟨5033,[(66026219018932111,75458536021636699),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f5033 : AnnotatedLeaf := [⟨⟨10561668475538031,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3626426826591298,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨676476476655285,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1538662450796097,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨55654359808347221,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t5033 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done .done)))))
def c5457 : Cut := ⟨5457,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f5457 : AnnotatedLeaf := [⟨⟨11671392089366095,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7515714488512879,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨20757835377027162,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 9 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2032503404895010,[0, 9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30080148678126787,[0, 9, 2, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 3 9 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t5457 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)) .done)
def cuts : List Cut := [c4208,c4229,c4519,c4840,c4917,c4940,c5033,c5457]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4208,t4208,c4208.box),(f4229,t4229,c4229.box),(f4519,t4519,c4519.box),(f4840,t4840,c4840.box),(f4917,t4917,c4917.box),(f4940,t4940,c4940.box),(f5033,t5033,c5033.box),(f5457,t5457,c5457.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4208 : FifthStrict.CornerKernel.rawCheck f4208 t4208 c4208.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4208 : StrictCut c4208 := physical c4208 f4208 t4208 check4208
theorem check4229 : FifthStrict.CornerKernel.rawCheck f4229 t4229 c4229.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4229 : StrictCut c4229 := physical c4229 f4229 t4229 check4229
theorem check4519 : FifthStrict.CornerKernel.rawCheck f4519 t4519 c4519.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4519 : StrictCut c4519 := physical c4519 f4519 t4519 check4519
theorem check4840 : FifthStrict.CornerKernel.rawCheck f4840 t4840 c4840.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4840 : StrictCut c4840 := physical c4840 f4840 t4840 check4840
theorem check4917 : FifthStrict.CornerKernel.rawCheck f4917 t4917 c4917.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4917 : StrictCut c4917 := physical c4917 f4917 t4917 check4917
theorem check4940 : FifthStrict.CornerKernel.rawCheck f4940 t4940 c4940.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4940 : StrictCut c4940 := physical c4940 f4940 t4940 check4940
theorem check5033 : FifthStrict.CornerKernel.rawCheck f5033 t5033 c5033.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5033 : StrictCut c5033 := physical c5033 f5033 t5033 check5033
theorem check5457 : FifthStrict.CornerKernel.rawCheck f5457 t5457 c5457.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5457 : StrictCut c5457 := physical c5457 f5457 t5457 check5457
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4208
  · exact area4229
  · exact area4519
  · exact area4840
  · exact area4917
  · exact area4940
  · exact area5033
  · exact area5457
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0858
